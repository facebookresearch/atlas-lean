/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.BaumWelchSingleSweep
public import CSLibExt.MachineLearning.Sequence.HiddenMarkovLaw
import Mathlib.Algebra.BigOperators.Field

/-!
# Single-sweep Baum–Welch counts on a sparse hidden Markov model

Churbanov and Winters-Hilt, *Implementing EM and Viterbi algorithms for Hidden Markov Model
in linear memory*, BMC Bioinformatics 9 (2008), 224, Methods, Eqs. (3)–(6), Theorem 1 and
Appendix A. Time `t` here is time `t + 1` in the paper: `x 0` is the first observation.

`sweep` tracks any mixture of transition and emission parameters in one table. If each
predecessor set contains every state with a nonzero transition into its destination, the `none`
column equals the forward vector. The other columns are indexed by the requested parameters,
not by observation times. We reuse the finite-path specifications `pathProb`, `pTrans`,
`pEmit`, `transPathSum`, and `emitPathSum`, and the separate time-counted sweeps and scaled
backward recurrences from `BaumWelchSingleSweep`.

`transition_update` and `emission_update` use the nonnegative, row-stochastic model
`HiddenMarkovLaw.Normalized`: structural zeros are allowed. Each update requires positive
observation likelihood and positivity of its own row denominator, not of the other row's.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace CSLibExt.MachineLearning.Sequence.SingleSweepBaumWelch

open Cslib.MachineLearning.Sequence.HiddenMarkov
open Cslib.MachineLearning.Sequence.HiddenMarkovLaw (Normalized toNonneg)
open Cslib.MachineLearning.Sequence.BaumWelch

variable {S O K : Type*} [Fintype S] [DecidableEq S] [DecidableEq O]

/-- For a real-weighted HMM on states $S$ and symbols $O$ with decidable equality, observations $x$,
finite predecessor sets $\mathrm{pred}(m)$, and a labeling of columns $K$ by transitions $(i, j)$ or
emissions $(i, \gamma)$, this is the table after $x_0, \dots, x_t$. At the first symbol the forward
column is $\pi(m)\, b(m, x_0)$, transition columns vanish, and matching emission columns receive the
forward weight. At each subsequent symbol every column propagates through $\mathrm{pred}$; a
transition column also receives the preceding forward weight times the new edge and emission weights
if $m = j$, and an emission column receives the new forward weight if both state and symbol match.
No support or normalization condition is imposed in the definition. Source: Churbanov and
Winters-Hilt (2008), Eqs. (3)–(6). -/
noncomputable def sweep (h : HMM S O ℝ) (x : ℕ → O) (pred : S → Finset S)
    (tag : K → (S × S) ⊕ (S × O)) : ℕ → Option K → S → ℝ
  | 0 => fun col m =>
    let α := h.init m * h.emit m (x 0)
    match col with
    | none => α
    | some p => match tag p with
      | .inl _ => 0
      | .inr (i, γ) => α * (if i = m then 1 else 0) * (if γ = x 0 then 1 else 0)
  | t + 1 =>
    let prev := sweep h x pred tag t
    let carry := fun (c : Option K) (m : S) =>
      (∑ n ∈ pred m, prev c n * h.trans n m) * h.emit m (x (t + 1))
    fun col m => match col with
      | none => carry none m
      | some p => match tag p with
        | .inl (i, j) =>
          prev none i * h.trans i m * h.emit m (x (t + 1)) * (if m = j then 1 else 0) +
            carry (some p) m
        | .inr (i, γ) =>
          carry none m * (if i = m then 1 else 0) * (if γ = x (t + 1) then 1 else 0) +
            carry (some p) m

omit [DecidableEq S] [DecidableEq O] in
private theorem sum_pred (h : HMM S O ℝ) (pred : S → Finset S)
    (hp : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m) (v : S → ℝ) (m : S) :
    ∑ n ∈ pred m, v n * h.trans n m = ∑ n, v n * h.trans n m := by
  refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn => ?_
  have hz : h.trans n m = 0 := not_ne_iff.mp (fun hne => hn (hp n m hne))
  rw [hz, mul_zero]

/-- For any real-weighted HMM with finite states and decidable state and symbol equality, any
observation stream, any labeling of columns by transitions or emissions, and predecessor sets
containing every edge of nonzero weight, the sweep at each $t$ returns the forward vector and, at
every final state $m$, the sum over paths of $t + 1$ states ending in $m$ of their joint weight
times the indicated path count. No positivity, terminal transition or nonzero likelihood is assumed.
Source: generalising Churbanov and Winters-Hilt (2008), Methods, Eqs. (3)–(6) and Theorem 1, which
state these path sums for hidden Markov models with probability parameters (Theorem 1 for the
emission counts). -/
theorem sweep_correct (h : HMM S O ℝ) (x : ℕ → O) (pred : S → Finset S)
    (hp : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m) (tag : K → (S × S) ⊕ (S × O)) (t : ℕ) :
    sweep h x pred tag t none = forward h x t ∧
      (∀ p i j, tag p = .inl (i, j) → sweep h x pred tag t (some p) = transPathSum h x i j t) ∧
      (∀ p i γ, tag p = .inr (i, γ) → sweep h x pred tag t (some p) = emitPathSum h x i γ t) := by
  induction t with
  | zero =>
    refine ⟨rfl, fun p i j hk => funext fun m => ?_, fun p i γ hk => funext fun m => ?_⟩
    · simp [sweep, hk, transPathSum_zero]
    · simp [sweep, hk, emitPathSum_zero, forward]
  | succ t ih =>
    obtain ⟨hf, ht, he⟩ := ih
    refine ⟨funext fun m => ?_, fun p i j hk => funext fun m => ?_,
      fun p i γ hk => funext fun m => ?_⟩
    · simp only [sweep, hf, sum_pred h pred hp, forward]
    · simp only [sweep, hk, hf, ht p i j hk, sum_pred h pred hp, transPathSum_succ, Finset.sum_mul]
    · simp only [sweep, hk, hf, he p i γ hk, sum_pred h pred hp, emitPathSum_succ, forward,
        Finset.sum_mul]

/-- For finite state and tracked-column types $S$ and $K$, the cell index set of one sweep slice
(one forward column and one per tracked parameter) has $(|K| + 1)\,|S|$ elements. This counts table
entries, not runtime allocations. Source: Churbanov and Winters-Hilt (2008), Methods, forward sweep,
which bounds the memory of the transition-count recurrence by $O(NQ)$. -/
theorem slice_card (S K : Type*) [Fintype S] [Fintype K] :
    Fintype.card (Option K × S) = (Fintype.card K + 1) * Fintype.card S := by simp

variable (h : HMM S O ℝ) (x : ℕ → O) (T : ℕ) (i : S)

/-- For a real-weighted finite-state HMM with decidable state equality, observations through $x_T$,
predecessor lists given as finite sets containing every nonzero incoming edge, and a nonempty finite
set $P$ of tracked transitions, the transition-only table agrees on each tracked column with the
time-counted transition program. If each state belongs to at most $d$ predecessor sets and
$1 \le d$, the program uses at most $11\,(T + 1)\,|S|\,|P|\,d$ arithmetic operations; the
corresponding compact slice has exactly $(|P| + 1)\,|S|$ cells. Symbol equality is decidable for the
mixed-table interface. Source: Churbanov and Winters-Hilt (2008), Methods, forward sweep, which
states the bounds $O(TNQQ_{\max})$ on time and $O(NQ)$ on memory. -/
theorem transition_resources (pred : S → Finset S) (hp : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m)
    (P : Finset (S × S)) (d : ℕ) (hd : ∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ d)
    (hd₁ : 1 ≤ d) (hP : 1 ≤ P.card) :
    let tab := sweep h x pred (fun p : P => .inl p.val) T
    let run := transSweepM h x pred P T
    (∀ p : P, tab (some p) = run.ret.2 p.val) ∧
      Fintype.card (Option P × S) = (P.card + 1) * Fintype.card S ∧
      run.time ≤ 11 * (T + 1) * Fintype.card S * P.card * d := by
  obtain ⟨_, ht, _⟩ := sweep_correct h x pred hp (fun p : P => .inl p.val) T
  refine ⟨fun p => (ht p p.val.1 p.val.2 rfl).trans ?_, by simp,
    transSweepM_time_le h x pred P T d hd hd₁ hP⟩
  exact ((transSweepM_ret h x pred hp P T).2 p.val p.property).symm

/-- For a real-weighted finite-state HMM with decidable state and symbol equality, observations
through $x_T$, predecessor sets containing every nonzero incoming edge, and a nonempty finite set
$P$ of tracked state-symbol pairs, the emission-only table agrees on each tracked column with the
time-counted emission program. If each state belongs to at most $d$ predecessor sets and $1 \le d$,
the program uses at most $12\,(T + 1)\,|S|\,|P|\,d$ arithmetic operations; the corresponding compact
slice has exactly $(|P| + 1)\,|S|$ cells. Taking all $D$ symbols in each of $E$ emitting states
gives $|P| = ED$. Source: Churbanov and Winters-Hilt (2008), Methods, forward sweep, which states
the bounds $O(TNEDQ_{\max})$ on time and $O(NED)$ on memory for discrete emissions. -/
theorem emission_resources (pred : S → Finset S) (hp : ∀ n m, h.trans n m ≠ 0 → n ∈ pred m)
    (P : Finset (S × O)) (d : ℕ) (hd : ∀ n, (Finset.univ.filter fun m => n ∈ pred m).card ≤ d)
    (hd₁ : 1 ≤ d) (hP : 1 ≤ P.card) :
    let tab := sweep h x pred (fun p : P => .inr p.val) T
    let run := emitSweepM h x pred P T
    (∀ p : P, tab (some p) = run.ret.2 p.val) ∧
      Fintype.card (Option P × S) = (P.card + 1) * Fintype.card S ∧
      run.time ≤ 12 * (T + 1) * Fintype.card S * P.card * d := by
  obtain ⟨_, _, he⟩ := sweep_correct h x pred hp (fun p : P => .inr p.val) T
  refine ⟨fun p => (he p p.val.1 p.val.2 rfl).trans ?_, by simp,
    emitSweepM_time_le h x pred P T d hd hd₁ hP⟩
  exact ((emitSweepM_ret h x pred hp P T).2 p.val p.property).symm

/-- For a finite-state real-weighted HMM with decidable state and symbol equality, observations
$x_0, \dots, x_T$, and state $i$, the END row sums the sweep's final-state entries, without another
transition. A left key $j$ tracks $i \to j$; a right key $\gamma$ tracks emission of $\gamma$ from
$i$. The predecessor sets consist exactly of the nonzero incoming edges. Source: Churbanov and
Winters-Hilt (2008), Methods, termination following Eqs. (4) and (6). -/
noncomputable def endRow : S ⊕ O → ℝ :=
  let pred := fun m => Finset.univ.filter (fun n => h.trans n m ≠ 0)
  let tag : S ⊕ O → (S × S) ⊕ (S × O) := Sum.elim (fun j => .inl (i, j)) (fun γ => .inr (i, γ))
  let tab := sweep h x pred tag T
  fun k => ∑ m, tab (some k) m

private theorem endRow_eq :
    (∀ j, endRow h x T i (.inl j) = ∑ m, transPathSum h x i j T m) ∧
    (∀ γ, endRow h x T i (.inr γ) = ∑ m, emitPathSum h x i γ T m) := by
  let pred := fun m => Finset.univ.filter (fun n => h.trans n m ≠ 0)
  let tag : S ⊕ O → (S × S) ⊕ (S × O) := Sum.elim (fun j => .inl (i, j)) (fun γ => .inr (i, γ))
  obtain ⟨_, ht, he⟩ := sweep_correct h x pred (fun n m hn => by simp [pred, hn]) tag T
  exact ⟨fun j => Finset.sum_congr rfl fun m _ => congrFun (ht (.inl j) i j rfl) m,
    fun γ => Finset.sum_congr rfl fun m _ => congrFun (he (.inr γ) i γ rfl) m⟩

/-- For a finite-state real-weighted HMM with decidable state and symbol equality, observations
through $x_T$, and state $i$, each END entry equals the sum over all paths of $T + 1$ states of
their joint weight times the number of uses of its transition or emission. No positivity is
required. Source: generalising Churbanov and Winters-Hilt (2008), Methods, the marginalization after
Eqs. (4) and (6), and Theorem 1, which state it for hidden Markov models with probability parameters
(Theorem 1 for the emission counts). -/
theorem endRow_eq_paths :
    (∀ j, endRow h x T i (.inl j) = ∑ z, pathProb h x T z * pTrans T z i j) ∧
    (∀ γ, endRow h x T i (.inr γ) = ∑ z, pathProb h x T z * pEmit T x z i γ) :=
  ⟨fun j => ((endRow_eq h x T i).1 j).trans (sum_transPathSum h x i j T),
    fun γ => ((endRow_eq h x T i).2 γ).trans (sum_emitPathSum h x i γ T)⟩

/-- For a finite-state real-weighted HMM with decidable state and symbol equality, observations
through $x_T$, a state $i$ and a transition or emission key, sum the path count weighted by joint
path weight divided by observation likelihood. This is a posterior mean for stochastic parameters
and positive likelihood; Lean's quotient is zero at zero likelihood. Source: Churbanov and
Winters-Hilt (2008), Methods, parameter updates. -/
noncomputable def posteriorRow (k : S ⊕ O) : ℝ :=
  ∑ z, pathProb h x T z / likelihood h x T * k.elim (pTrans T z i) (pEmit T x z i)

private theorem endRow_div (k : S ⊕ O) :
    endRow h x T i k / likelihood h x T = posteriorRow h x T i k := by
  cases k with
  | inl j => simp only [(endRow_eq_paths h x T i).1, posteriorRow, Sum.elim_inl, Finset.sum_div,
      div_mul_eq_mul_div]
  | inr γ => simp only [(endRow_eq_paths h x T i).2, posteriorRow, Sum.elim_inr, Finset.sum_div,
      div_mul_eq_mul_div]

private theorem normalize_counts {A : Type*} [Fintype A] (v p : A → ℝ) {L : ℝ}
    (hL : 0 < L) (he : ∀ j, v j / L = p j) (hv : ∀ j, 0 ≤ v j) (hd : 0 < ∑ j, v j) :
    (∀ j, 0 ≤ v j / ∑ k, v k ∧ v j / (∑ k, v k) = p j / ∑ k, p k) ∧
      (∑ j, v j / ∑ k, v k) = 1 := by
  refine ⟨fun j => ⟨div_nonneg (hv j) hd.le, ?_⟩, ?_⟩
  · simp only [← he, ← Finset.sum_div, div_div_div_cancel_right₀ hL.ne']
  · rw [← Finset.sum_div, div_self hd.ne']

/-- Let states and symbols be finite with decidable equality. For a nonnegative HMM with unit-sum
initial distribution, transition rows and emission rows, observations through $x_T$ of positive
likelihood, and a state $i$ with positive total END count on its nonzero outgoing edges, dividing
each transition END entry by that total gives the posterior-mean Baum–Welch ratio over all
destinations. The entries are nonnegative, sum to one, and vanish on forbidden edges. Source:
Churbanov and Winters-Hilt (2008), Methods, transition update after Eq. (4). -/
theorem transition_update [Fintype O] (hn : Normalized h) (hl : 0 < likelihood h x T)
    (hd : 0 < ∑ j ∈ Finset.univ.filter (h.trans i · ≠ 0), endRow h x T i (.inl j)) :
    let a := fun j => endRow h x T i (.inl j) /
      ∑ k ∈ Finset.univ.filter (h.trans i · ≠ 0), endRow h x T i (.inl k)
    (∀ j, 0 ≤ a j ∧ a j = posteriorRow h x T i (.inl j) / ∑ k, posteriorRow h x T i (.inl k)) ∧
      (∑ j, a j) = 1 ∧ ∀ j, h.trans i j = 0 → a j = 0 := by
  dsimp only
  have hz (j : S) (hj : h.trans i j = 0) : endRow h x T i (.inl j) = 0 :=
    ((endRow_eq h x T i).1 j).trans (sum_transPathSum_eq_zero h x i j T hj)
  have hs : (∑ j ∈ Finset.univ.filter (h.trans i · ≠ 0), endRow h x T i (.inl j)) =
      ∑ j, endRow h x T i (.inl j) := Finset.sum_filter_of_ne fun j _ hj h0 => hj (hz j h0)
  rw [hs] at hd ⊢
  have hv (j : S) : 0 ≤ endRow h x T i (.inl j) := by
    rw [(endRow_eq_paths h x T i).1]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (pathProb_nonneg x (toNonneg S O h hn) T z)
      (pTrans_nonneg T z i j)
  obtain ⟨hr, hu⟩ := normalize_counts _ _ hl (fun j => endRow_div h x T i (.inl j)) hv hd
  exact ⟨hr, hu, fun j hj => by rw [hz j hj, zero_div]⟩

/-- Let states and symbols be finite with decidable equality. For a nonnegative HMM with unit-sum
initial distribution, transition rows and emission rows, observations through $x_T$ of positive
likelihood, and a state $i$ with positive total emission END count, dividing each emission END entry
by that total gives its posterior-mean Baum–Welch ratio. The entries are nonnegative and sum to one.
No transition count or symbol coverage is required. Source: Churbanov and Winters-Hilt (2008),
Methods, emission update after Eq. (6). -/
theorem emission_update [Fintype O] (hn : Normalized h) (hl : 0 < likelihood h x T)
    (hd : 0 < ∑ γ, endRow h x T i (.inr γ)) :
    let b := fun γ => endRow h x T i (.inr γ) / ∑ δ, endRow h x T i (.inr δ)
    (∀ γ, 0 ≤ b γ ∧ b γ = posteriorRow h x T i (.inr γ) / ∑ δ, posteriorRow h x T i (.inr δ)) ∧
      (∑ γ, b γ) = 1 := by
  apply normalize_counts _ _ hl (fun γ => endRow_div h x T i (.inr γ)) _ hd
  intro γ
  rw [(endRow_eq_paths h x T i).2]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (pathProb_nonneg x (toNonneg S O h hn) T z)
    (pEmit_nonneg T x z i γ)

/-- For a finite-state real-weighted HMM with decidable state and symbol equality and a prefix
$x_0, \dots, x_T$, assume the sum of the backward weights is nonzero at every split $k + t = T$. For
any state $i$, each scaled backward transition or emission total at time zero, weighted by the first
observation and initial state, is the corresponding forward END entry times the inverse sum of the
time-zero backward weights. Source: generalising Churbanov and Winters-Hilt (2008), Appendix A,
Theorems 2–4, which state the scaling relationships for hidden Markov models with probability
parameters. -/
theorem scaled_totals (hβ : ∀ k t, k + t = T → ∑ m, backward h x k t m ≠ 0) :
    (∀ j, ∑ m, scaledTransBack h x i j T 0 m * h.init m * h.emit m (x 0) =
      (∑ m, backward h x T 0 m)⁻¹ * endRow h x T i (.inl j)) ∧
    (∀ γ, ∑ m, scaledEmitBack h x i γ T 0 m * h.init m * h.emit m (x 0) =
      (∑ m, backward h x T 0 m)⁻¹ * endRow h x T i (.inr γ)) := by
  simp only [(endRow_eq h x T i).1, (endRow_eq h x T i).2, sum_scaledTransBack hβ,
    sum_scaledEmitBack hβ, implies_true, and_self]

/-- For a real-weighted HMM with finite state and symbol types and decidable equality, a prefix
$x_0, \dots, x_T$, any state $i$, and nonzero sums of backward weights at every split $k + t = T$,
the ratios of scaled backward totals equal the ratios of forward END counts: over nonzero outgoing
edges for transitions and over all symbols for emissions. Division is totalized at zero;
`transition_update` and `emission_update` give the probability interpretation under their
hypotheses: normalized parameters, positive likelihood and a positive row denominator. Source:
generalising Churbanov and Winters-Hilt (2008), Appendix A and "Parameters update", which state it
for hidden Markov models with probability parameters. -/
theorem scaled_updates [Fintype O] (hβ : ∀ k t, k + t = T → ∑ m, backward h x k t m ≠ 0) :
    let a := fun j => ∑ m, scaledTransBack h x i j T 0 m * h.init m * h.emit m (x 0)
    let b := fun γ => ∑ m, scaledEmitBack h x i γ T 0 m * h.init m * h.emit m (x 0)
    let out := Finset.univ.filter (h.trans i · ≠ 0)
    (∀ j, a j / (∑ k ∈ out, a k) = endRow h x T i (.inl j) / ∑ k ∈ out, endRow h x T i (.inl k)) ∧
    (∀ γ, b γ / (∑ δ, b δ) = endRow h x T i (.inr γ) / ∑ δ, endRow h x T i (.inr δ)) := by
  dsimp only
  obtain ⟨ht, he⟩ := scaled_totals h x T i hβ
  have hd := inv_ne_zero (hβ T 0 (Nat.add_zero T))
  constructor
  · intro j
    simp only [ht, ← Finset.mul_sum, mul_div_mul_left _ _ hd]
  · intro γ
    simp only [he, ← Finset.mul_sum, mul_div_mul_left _ _ hd]

/-- On finite state and symbol types with decidable equality, suppose the initial probabilities and
all transition and emission probabilities are strictly positive and each distribution sums to one.
For one sequence $x_0, \dots, x_T$ with $T > 0$ and every symbol observed, its Baum–Welch step at
any state $i$ normalizes the sweep's transition END row over nonzero outgoing edges and its emission
END row over all symbols. The initial estimate normalizes forward times backward weight at time
zero. Source: Churbanov and Winters-Hilt (2008), parameter updates. -/
theorem emStep_eq_endRow [Fintype O] (model : ValidHMM S O) (hx : Rich T fun _ : Fin 1 => x) :
    let updated := (emStep T (fun _ => x) hx model).1
    (∀ j, updated.trans i j = endRow model.1 x T i (.inl j) /
      ∑ k ∈ Finset.univ.filter (model.1.trans i · ≠ 0), endRow model.1 x T i (.inl k)) ∧
    (∀ γ, updated.emit i γ = endRow model.1 x T i (.inr γ) / ∑ δ, endRow model.1 x T i (.inr δ)) ∧
    updated.init i = forward model.1 x 0 i * backward model.1 x T 0 i /
      ∑ m, forward model.1 x 0 m * backward model.1 x T 0 m := by
  dsimp only
  simp only [(endRow_eq model.1 x T i).1, (endRow_eq model.1 x T i).2]
  exact ⟨emStep_trans_eq T x hx model i, emStep_emit_eq T x hx model i,
    emStep_init_eq T x hx model i⟩

end CSLibExt.MachineLearning.Sequence.SingleSweepBaumWelch
