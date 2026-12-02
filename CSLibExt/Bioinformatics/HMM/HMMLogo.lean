/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.ProfileHMM
public import CSLibExt.Bioinformatics.Motifs.PWM
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# HMM logos

Hitting probabilities and expected contributions of the states of a profile HMM, and the HMM
logo built from them (Schuster-Böckler, Schultz and Rahmann 2004).

A walk through a profile HMM (`ProfileHMM.lean`) from the begin state to the end state is given by
the types of the states it visits: a match or delete state is at the next node, an insert state at
the current one. Its weight `walkProb` is the product of its transition weights; emissions do
not enter. `IsStochastic` says that the transition weights are the probabilities of a profile HMM
with insert states at nodes `1, …, L - 1`, whether Plan 7 (`IsPlan7`) or the SAM-type
architecture, which also allows `D i → I i` and `I i → D (i + 1)`, and that each insert state's
self-loop has probability less than `1`. The walk weights are then nonnegative and sum to `1`, so
they are the law of a random walk. The hitting probability `hit s i` of the state of type `s` at
node `i` is then the probability that a random walk visits it; the contribution of a match or
insert state is the number of its visits (each emits one letter), and `contrib s i` is its
expectation.

## Main results

* `hit_contrib`: the walk probabilities sum to `1`; a walk of positive probability visits exactly
  one of `M i`, `D i`, and `h(D i) = 1 - h(M i)`; `h(M 1) = A(B, M 1)`;
  `h(I i) = h(M i) A(M i, I i) + h(D i) A(D i, I i)` and
  `h(M (i + 1)) = h(M i) A(M i, M (i + 1)) + h(D i) A(D i, M (i + 1)) + h(I i) μ` with
  `μ = A(I i, M (i + 1)) / (1 - A(I i, I i))`, which is `1` for Plan 7; the forward pass `hitPass`
  computes all of them with `11` arithmetic operations per node; `c(M i) = h(M i)`; the number
  of letters an insert state emits is geometric given a visit, and
  `c(I i) = h(I i) / (1 - A(I i, I i)) ≥ h(I i)`; the expected length of the emitted sequence is
  `∑ h(M i) + ∑ h(I i) / (1 - A(I i, I i))`, which is the total width of the HMM logo `logo`.

## Proof outline

The proofs map the weights to `ℝ≥0∞`. Splitting a walk after each of its prefixes, the expected
number of visits to a state is the total weight of the prefixes that end there times the
probability of going on from the state to the end state, which is `1` by backward induction over
the nodes, with a geometric series at each insert state. The prefix weights satisfy forward
recursions.

## Cost model

`hitPass` charges one unit for each of the eleven additions, subtractions, multiplications and
divisions of real numbers that it makes at a node; reading a transition probability is free.

## References

* B. Schuster-Böckler, J. Schultz and S. Rahmann, *HMM Logos for visualization of protein
  families*, BMC Bioinformatics 5 (2004), 7.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.HMM

open scoped ENNReal
open Cslib.Algorithms.Lean (TimeM)

namespace ProfileHMM

variable {L : ℕ} {α R : Type*}

-- The state entered from `q` by a move to a state of type `t`: inserts stay at the node.
def next (q : ProfileState × ℕ) (t : ProfileState) : ProfileState × ℕ :=
  (t, if t = .I then q.2 else q.2 + 1)

-- The states a walk visits after `q`, in order.
def visitsFrom : ProfileState × ℕ → List ProfileState → List (ProfileState × ℕ)
  | _, [] => []
  | q, t :: w => next q t :: visitsFrom (next q t) w

section Semiring

variable [Semiring R] (h : ProfileHMM L α R)

-- The weight of the moves `w` from `q`, ending at the end state.
def walkFrom : ProfileState × ℕ → List ProfileState → R
  | q, [] => if q.2 = L then h.stop q.1 else 0
  | q, t :: w => h.trans q.2 q.1 t * walkFrom (next q t) w

-- The weight of the moves `u` from `q`, without the exit.
private def prefixFrom : ProfileState × ℕ → List ProfileState → R
  | _, [] => 1
  | q, t :: w => h.trans q.2 q.1 t * prefixFrom (next q t) w

private theorem walkFrom_append (q : ProfileState × ℕ) (u v : List ProfileState) :
    h.walkFrom q (u ++ v) = h.prefixFrom q u * h.walkFrom (u.foldl next q) v := by
  induction u generalizing q with
  | nil => simp [prefixFrom]
  | cons t u ih => simp [walkFrom, prefixFrom, ih, mul_assoc]

private theorem prefixFrom_append (q : ProfileState × ℕ) (u v : List ProfileState) :
    h.prefixFrom q (u ++ v) = h.prefixFrom q u * h.prefixFrom (u.foldl next q) v := by
  induction u generalizing q with
  | nil => simp [prefixFrom]
  | cons t u ih => simp [prefixFrom, ih, mul_assoc]

private theorem walkFrom_eq_zero_of_lt {q : ProfileState × ℕ} (hq : L < q.2)
    (w : List ProfileState) : h.walkFrom q w = 0 := by
  induction w generalizing q with
  | nil => simp [walkFrom, hq.ne']
  | cons t w ih =>
    simp only [walkFrom]
    rw [ih (by unfold next; split_ifs <;> simp <;> omega), mul_zero]

end Semiring

private theorem visitsFrom_append (q : ProfileState × ℕ) (u v : List ProfileState) :
    visitsFrom q (u ++ v) = visitsFrom q u ++ visitsFrom (u.foldl next q) v := by
  induction u generalizing q with
  | nil => simp [visitsFrom]
  | cons t u ih => simp [visitsFrom, ih]

private theorem le_of_mem_visitsFrom {q r : ProfileState × ℕ} {w : List ProfileState}
    (hr : r ∈ visitsFrom q w) : q.2 ≤ r.2 := by
  induction w generalizing q with
  | nil => simp [visitsFrom] at hr
  | cons t w ih =>
    simp only [visitsFrom, List.mem_cons] at hr
    have : q.2 ≤ (next q t).2 := by unfold next; split_ifs <;> simp
    rcases hr with rfl | hr
    · exact this
    · exact this.trans (ih hr)

private theorem lt_of_mem_visitsFrom {q r : ProfileState × ℕ} {w : List ProfileState}
    (hr : r ∈ visitsFrom q w) (hI : r.1 ≠ .I) : q.2 < r.2 := by
  induction w generalizing q with
  | nil => simp [visitsFrom] at hr
  | cons t w ih =>
    simp only [visitsFrom, List.mem_cons] at hr
    rcases hr with rfl | hr
    · unfold next at hI ⊢; split_ifs with ht <;> simp_all
    · have h1 := le_of_mem_visitsFrom hr
      have : q.2 ≤ (next q t).2 := by unfold next; split_ifs <;> simp
      exact lt_of_le_of_lt this (ih hr) |>.trans_le' le_rfl

/-! ### Reindexing sums over walks -/

section Tsum

variable {β : Type*}

private theorem tsum_list_eq (f : List β → ℝ≥0∞) :
    ∑' w, f w = f [] + ∑' p : β × List β, f (p.1 :: p.2) := by
  rw [tsum_eq_add_tsum_ite []]
  congr 1
  have hinj : Function.Injective (fun p : β × List β => p.1 :: p.2) := by
    rintro ⟨a, l⟩ ⟨b, m⟩ h; simpa using h
  rw [← hinj.tsum_eq]
  · simp
  · intro w hw
    cases w with
    | nil => simp at hw
    | cons a l => exact ⟨(a, l), rfl⟩

private theorem tsum_take_drop (f : List β → List β → ℝ≥0∞) :
    ∑' w : List β, ∑ j ∈ Finset.range (w.length + 1), f (w.take j) (w.drop j) =
      ∑' u, ∑' v, f u v := by
  rw [← tsum_prod]
  let F : List β × ℕ → ℝ≥0∞ := fun x : List β × ℕ =>
    if x.2 ≤ x.1.length then f (x.1.take x.2) (x.1.drop x.2) else 0
  have hinj : Function.Injective (fun p : List β × List β => (p.1 ++ p.2, p.1.length)) := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have := List.append_inj h1 h2
    simp [this.1, this.2]
  have hF : ∀ p : List β × List β, F (p.1 ++ p.2, p.1.length) = f p.1 p.2 := by
    rintro ⟨u, v⟩; simp [F]
  have key : ∑' p : List β × List β, f p.1 p.2 = ∑' x, F x := by
    rw [← hinj.tsum_eq]
    · exact tsum_congr fun p => (hF p).symm
    · intro x hx
      by_cases hle : x.2 ≤ x.1.length
      · refine ⟨(x.1.take x.2, x.1.drop x.2), ?_⟩
        simp [List.take_append_drop, Nat.min_eq_left hle]
      · simp [F, hle] at hx
  rw [key, tsum_prod']
  refine tsum_congr fun w => ?_
  rw [tsum_eq_sum (s := Finset.range (w.length + 1))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    simp [F, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  · intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    simp [F, show ¬ j ≤ w.length by omega]

private theorem exists_replicate_append (c : β) (w : List β) :
    ∃ n v, v.head? ≠ some c ∧ w = List.replicate n c ++ v := by
  induction w with
  | nil => exact ⟨0, [], by simp, rfl⟩
  | cons a w ih =>
    by_cases ha : a = c
    · obtain ⟨n, v, hv, rfl⟩ := ih
      exact ⟨n + 1, v, hv, by simp [ha, List.replicate_succ]⟩
    · exact ⟨0, a :: w, by simpa using ha, rfl⟩

private theorem replicate_append_inj {c : β} {n n' : ℕ} {v v' : List β} (hv : v.head? ≠ some c)
    (hv' : v'.head? ≠ some c) (h : List.replicate n c ++ v = List.replicate n' c ++ v') :
    n = n' ∧ v = v' := by
  induction n generalizing n' with
  | zero =>
    cases n' with
    | zero => simpa using h
    | succ m => subst h; simp [List.replicate_succ] at hv
  | succ m ih =>
    cases n' with
    | zero => subst h; simp [List.replicate_succ] at hv'
    | succ k =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih h
      exact ⟨by omega, this.2⟩

private theorem tsum_replicate_append [DecidableEq β] (c : β) (f : List β → ℝ≥0∞) :
    ∑' w, f w = ∑' n : ℕ, ∑' v : List β,
      (if v.head? = some c then 0 else f (List.replicate n c ++ v)) := by
  set s : Set (ℕ × List β) := {p | p.2.head? ≠ some c} with hs
  let g : s → List β := fun p => List.replicate p.1.1 c ++ p.1.2
  have hinj : Function.Injective g := by
    rintro ⟨⟨n, v⟩, hv⟩ ⟨⟨n', v'⟩, hv'⟩ h
    obtain ⟨rfl, rfl⟩ := replicate_append_inj hv hv' h
    rfl
  have hsurj : Function.Surjective g := by
    intro w
    obtain ⟨n, v, hv, rfl⟩ := exists_replicate_append c w
    exact ⟨⟨(n, v), hv⟩, rfl⟩
  rw [← tsum_prod, ← (Equiv.ofBijective g ⟨hinj, hsurj⟩).tsum_eq,
    ← tsum_subtype_eq_of_support_subset (s := s)]
  · refine tsum_congr fun p => ?_
    have hp : p.1.2.head? ≠ some c := p.2
    simp only [hp, ↓reduceIte]
    rfl
  · intro p hp
    exact fun hc => hp (by simp [hc])

end Tsum

private theorem tsum_profileState (f : ProfileState → ℝ≥0∞) : ∑' t, f t = f .M + f .I + f .D := by
  rw [tsum_eq_sum (s := {.M, .I, .D}) (fun t ht => by cases t <;> simp at ht)]
  simp [add_assoc]

private theorem tsum_list_profileState (f : List ProfileState → ℝ≥0∞) :
    ∑' w, f w = f [] + (∑' w, f (.M :: w) + ∑' w, f (.I :: w) + ∑' w, f (.D :: w)) := by
  rw [tsum_list_eq, tsum_prod (f := fun a b => f (a :: b)), tsum_profileState]

/-! ### The model -/

section Real

variable (h : ProfileHMM L α ℝ)

/-- **Probability of a walk through a profile HMM.** A walk from the begin state to the end state
is given by the list `w` of the types of the states it visits after the begin state: a state of
type `M` or `D` is at the node after the current one, a state of type `I` at the current node. Its
weight is the product of the transition weights `trans k s t` along the walk and of the weight
`stop s` of the exit from its last state, of type `s`, to the end state when that state is at
node `L`, and `0` otherwise. Emission weights do not enter.

Source: Schuster-Böckler, Schultz and Rahmann (2004), Background: a path through the main
model from the begin state to the end state follows the transition probabilities. -/
def walkProb (w : List ProfileState) : ℝ := h.walkFrom (.M, 0) w

/-- **Hitting probability of a profile HMM state.** The sum `∑'` of the weights `walkProb` of the
walks that visit the state of type `s` at node `i` after the begin state. The begin state is not
counted as a visit, so the value for the begin state `(M, 0)` is `0`; and, as `∑'` is, the sum is
`0` when the family of weights is not summable.

Source: Schuster-Böckler, Schultz and Rahmann (2004), Definition 1. -/
noncomputable def hit (s : ProfileState) (i : ℕ) : ℝ :=
  ∑' w, if (s, i) ∈ visitsFrom (.M, 0) w then h.walkProb w else 0

-- The number of letters that the state of type `s` at node `i` emits along the walk `w`: one
-- per visit to a match or insert state, none for a delete state.
def letters (s : ProfileState) (i : ℕ) (w : List ProfileState) : ℕ :=
  if s = .D then 0 else (visitsFrom (.M, 0) w).count (s, i)

/-- **Expected contribution of a profile HMM state.** Each visit to a match or insert state emits
one letter, and a delete state emits none. The contribution of the state of type `s` at node `i` to
a walk is the number of letters it emits along the walk, and `contrib s i` is the sum `∑'` over
walks of the contribution times the weight `walkProb` of the walk, which is `0` when that family
is not summable.

Source: Schuster-Böckler, Schultz and Rahmann (2004), Definition 2. -/
noncomputable def contrib (s : ProfileState) (i : ℕ) : ℝ :=
  ∑' w, (letters s i w : ℝ) * h.walkProb w

/-- **Expected length of the sequence a profile HMM emits.** The sum `∑'` over walks of the number
of visits the walk makes to match and insert states (each visit emits one letter) times the
weight `walkProb` of the walk, which is `0` when that family is not summable.

Source: Schuster-Böckler, Schultz and Rahmann (2004), Proposition 3 (the expected number of
emitted letters). -/
noncomputable def expectedLength : ℝ :=
  ∑' w, ((w.count .M + w.count .I : ℕ) : ℝ) * h.walkProb w

/-- **Transition probabilities of a profile HMM.** The transition weights of `h` are those of a
profile HMM with insert states at nodes `1, …, L - 1`: no transition enters an insert state at
node `0` or `L`; at each node `k < L`, the weights out of its states (at node `0` only the begin
state, of type `M`) are nonnegative and sum to `1` over the next match, delete and insert state;
the match and delete states at node `L` (the begin state if `L = 0`) go to the end state with
weight `stop = 1`; and the self-loop of each insert state has weight less than `1`. Plan 7
(`IsPlan7`) forbids `D → I` and `I → D` transitions besides; the SAM-type architecture allows them.

Source: Schuster-Böckler, Schultz and Rahmann (2004), Background: transition probabilities
with `A s t ≥ 0` and `∑ t, A s t = 1`, and the Plan 7 and SAM topologies; Results, HMM Logo
concepts: insert states at positions `1, …, L - 1`. The bound on self-loops is an assumption: the
source's Proposition 2 divides by `1 - A(I i, I i)`. -/
structure IsStochastic : Prop where
  /-- No transition enters an insert state at node `0`. -/
  no_I₀ : ∀ s, h.trans 0 s .I = 0
  /-- No transition enters an insert state at node `L`. -/
  no_I_last : ∀ s, h.trans L s .I = 0
  /-- At each node `k < L`, the transition weights out of its states (at node `0` only the
  begin state) are nonnegative. -/
  nonneg : ∀ k < L, ∀ s t, (k = 0 → s = .M) → 0 ≤ h.trans k s t
  /-- At each node `k < L`, the transition weights out of its states (at node `0` only the
  begin state) sum to `1`. -/
  sum_eq_one : ∀ k < L, ∀ s, (k = 0 → s = .M) →
    h.trans k s .M + h.trans k s .D + h.trans k s .I = 1
  /-- The match and delete states at node `L` (the begin state if `L = 0`) go to the end state
  with weight `1`. -/
  stop_eq_one : ∀ s, s ≠ .I → (L = 0 → s = .M) → h.stop s = 1
  /-- Every insert state's self-loop has weight less than `1`. -/
  self_lt_one : ∀ k, 0 < k → k < L → h.trans k .I .I < 1

-- The transition weights in `ℝ≥0∞`.
private noncomputable def toENNReal : ProfileHMM L α ℝ≥0∞ where
  trans k s t := ENNReal.ofReal (h.trans k s t)
  stop s := ENNReal.ofReal (h.stop s)
  emitM _ _ := 0
  emitI _ _ := 0

end Real

-- The states of the model: the begin state `(M, 0)`, the match and delete states at nodes
-- `1, …, L` and the insert states at nodes `1, …, L - 1`.
private def IsState (L : ℕ) (q : ProfileState × ℕ) : Prop :=
  q.2 ≤ L ∧ (q.2 = 0 → q.1 = .M) ∧ (q.1 = .I → 0 < q.2 ∧ q.2 < L)

private theorem isState_next_or {h : ProfileHMM L α ℝ} (hs : h.IsStochastic) {q : ProfileState × ℕ}
    (hq : IsState L q) (t : ProfileState) :
    IsState L (next q t) ∨ h.trans q.2 q.1 t = 0 ∨ L < (next q t).2 := by
  by_cases hn : IsState L (next q t)
  · exact Or.inl hn
  right
  by_cases ht : t = .I
  · subst ht
    left
    rw [show next q .I = (.I, q.2) by simp [next]] at hn
    have hn' : ¬ (0 < q.2 ∧ q.2 < L) := fun h' =>
      hn ⟨hq.1, fun h0 => absurd h0 (by omega), fun _ => h'⟩
    rcases Nat.eq_zero_or_pos q.2 with h0 | h0
    · rw [h0]; exact hs.no_I₀ _
    · have : q.2 = L := by have := hq.1; omega
      rw [this]; exact hs.no_I_last _
  · right
    rw [show next q t = (t, q.2 + 1) by simp [next, ht]] at hn ⊢
    by_contra hle
    exact hn ⟨by simp only at hle ⊢; omega, fun h0 => absurd h0 (by simp), fun h => absurd h ht⟩

private theorem walkFrom_toENNReal {h : ProfileHMM L α ℝ} (hs : h.IsStochastic)
    {q : ProfileState × ℕ} (hq : IsState L q) (w : List ProfileState) :
    0 ≤ h.walkFrom q w ∧ ENNReal.ofReal (h.walkFrom q w) = h.toENNReal.walkFrom q w := by
  induction w generalizing q with
  | nil =>
    simp only [walkFrom, toENNReal]
    split_ifs with hL
    · have hI : q.1 ≠ .I := fun hI => by have := (hq.2.2 hI).2; omega
      have h1 := hs.stop_eq_one q.1 hI (fun h0 => hq.2.1 (by omega))
      simp [h1]
    · simp
  | cons t w ih =>
    simp only [walkFrom]
    by_cases hn : IsState L (next q t)
    · have ht : 0 ≤ h.trans q.2 q.1 t := by
        refine hs.nonneg _ ?_ _ _ hq.2.1
        rcases t with _ | _ | _ <;> simp only [IsState, next] at hn <;> simp at hn <;> omega
      obtain ⟨h0, h1⟩ := ih hn
      refine ⟨mul_nonneg ht h0, ?_⟩
      rw [ENNReal.ofReal_mul ht, h1]
      rfl
    · have key := (isState_next_or hs hq t).resolve_left hn
      rcases key with h0 | hlt
      · simp [h0, toENNReal]
      · simp [walkFrom_eq_zero_of_lt _ hlt]

/-! ### Exit probabilities -/

private theorem tsum_walkFrom (g : ProfileHMM L α ℝ≥0∞) (q : ProfileState × ℕ) :
    ∑' w, g.walkFrom q w = g.walkFrom q [] +
      (g.trans q.2 q.1 .M * ∑' w, g.walkFrom (next q .M) w +
        g.trans q.2 q.1 .I * ∑' w, g.walkFrom (next q .I) w +
        g.trans q.2 q.1 .D * ∑' w, g.walkFrom (next q .D) w) := by
  rw [tsum_list_profileState]
  simp only [walkFrom, ENNReal.tsum_mul_left]

private theorem foldl_next_replicate_I (k n : ℕ) :
    (List.replicate n ProfileState.I).foldl next (.I, k) = (.I, k) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, next] using ih

private theorem prefixFrom_replicate_I [Semiring R] (h : ProfileHMM L α R) (k n : ℕ) :
    h.prefixFrom (.I, k) (List.replicate n .I) = h.trans k .I .I ^ n := by
  induction n with
  | zero => simp [prefixFrom]
  | succ n ih =>
    rw [List.replicate_succ, prefixFrom, show next (.I, k) .I = (.I, k) by simp [next], ih,
      pow_succ']

private theorem tsum_walkFrom_I_exit (g : ProfileHMM L α ℝ≥0∞) {k : ℕ} (hk : k ≠ L) :
    ∑' v, (if v.head? = some .I then 0 else g.walkFrom (.I, k) v) =
      g.trans k .I .M * ∑' w, g.walkFrom (.M, k + 1) w +
        g.trans k .I .D * ∑' w, g.walkFrom (.D, k + 1) w := by
  rw [tsum_list_profileState]
  simp [walkFrom, hk, next, ENNReal.tsum_mul_left]

private theorem tsum_walkFrom_I (g : ProfileHMM L α ℝ≥0∞) {k : ℕ} (hk : k ≠ L) :
    ∑' w, g.walkFrom (.I, k) w = (1 - g.trans k .I .I)⁻¹ *
      (g.trans k .I .M * ∑' w, g.walkFrom (.M, k + 1) w +
        g.trans k .I .D * ∑' w, g.walkFrom (.D, k + 1) w) := by
  rw [tsum_replicate_append .I]
  have hrep : ∀ n v, g.walkFrom (.I, k) (List.replicate n .I ++ v) =
      g.trans k .I .I ^ n * g.walkFrom (.I, k) v := by
    intro n v; rw [walkFrom_append, prefixFrom_replicate_I, foldl_next_replicate_I]
  have hn : ∀ n, (∑' v : List ProfileState, if v.head? = some .I then 0 else
      g.walkFrom (.I, k) (List.replicate n .I ++ v)) = g.trans k .I .I ^ n *
        ∑' v : List ProfileState, if v.head? = some .I then 0 else g.walkFrom (.I, k) v := by
    intro n
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    split_ifs <;> simp [hrep]
  simp only [hn, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  rw [tsum_walkFrom_I_exit g hk]

section Stochastic

variable {h : ProfileHMM L α ℝ} (hs : h.IsStochastic)
include hs

private theorem toENNReal_sum {k : ℕ} {s : ProfileState} (hk : k < L) (h0 : k = 0 → s = .M) :
    h.toENNReal.trans k s .M + h.toENNReal.trans k s .D + h.toENNReal.trans k s .I = 1 := by
  simp only [toENNReal]
  rw [← ENNReal.ofReal_add (hs.nonneg k hk s _ h0) (hs.nonneg k hk s _ h0),
    ← ENNReal.ofReal_add (add_nonneg (hs.nonneg k hk s _ h0) (hs.nonneg k hk s _ h0))
      (hs.nonneg k hk s _ h0), hs.sum_eq_one k hk s h0, ENNReal.ofReal_one]

private theorem toENNReal_self_lt_one {k : ℕ} (hk0 : 0 < k) (hk : k < L) :
    h.toENNReal.trans k .I .I < 1 := by
  simp only [toENNReal]
  exact ENNReal.ofReal_lt_one.mpr (hs.self_lt_one k hk0 hk)

private theorem toENNReal_exit_I {k : ℕ} (hk0 : 0 < k) (hk : k < L) :
    h.toENNReal.trans k .I .M + h.toENNReal.trans k .I .D = 1 - h.toENNReal.trans k .I .I :=
  ENNReal.eq_sub_of_add_eq (by simp [toENNReal]) (toENNReal_sum hs hk (by omega))

private theorem inv_one_sub_mul_one_sub {k : ℕ} (hk0 : 0 < k) (hk : k < L) :
    (1 - h.toENNReal.trans k .I .I)⁻¹ * (1 - h.toENNReal.trans k .I .I) = 1 :=
  ENNReal.inv_mul_cancel (tsub_pos_iff_lt.mpr (toENNReal_self_lt_one hs hk0 hk)).ne'
    (ENNReal.sub_ne_top ENNReal.one_ne_top)

private theorem tsum_walkFrom_I_eq_one {k : ℕ} (hk0 : 0 < k) (hk : k < L)
    (hM : ∑' w, h.toENNReal.walkFrom (.M, k + 1) w = 1)
    (hD : ∑' w, h.toENNReal.walkFrom (.D, k + 1) w = 1) :
    ∑' w, h.toENNReal.walkFrom (.I, k) w = 1 := by
  rw [tsum_walkFrom_I _ hk.ne, hM, hD, mul_one, mul_one, toENNReal_exit_I hs hk0 hk,
    inv_one_sub_mul_one_sub hs hk0 hk]

private theorem tsum_walkFrom_eq_one {q : ProfileState × ℕ} (hq : IsState L q) :
    ∑' w, h.toENNReal.walkFrom q w = 1 := by
  suffices H : ∀ n, ∀ q : ProfileState × ℕ, IsState L q → L - q.2 ≤ n →
      ∑' w, h.toENNReal.walkFrom q w = 1 from H _ q hq le_rfl
  intro n
  induction n with
  | zero =>
    rintro ⟨s, k⟩ hq hn
    have hL : k = L := by have := hq.1; simp at hn ⊢; omega
    subst hL
    have hI : s ≠ .I := fun hI => by have := (hq.2.2 hI).2; simp at this
    have hpast : ∀ t : ProfileState, t ≠ .I →
        ∑' w, h.toENNReal.walkFrom (next (s, k) t) w = 0 := by
      intro t ht
      simp [walkFrom_eq_zero_of_lt _ (show k < (next (s, k) t).2 by simp [next, ht])]
    rw [tsum_walkFrom, hpast .M (by decide), hpast .D (by decide)]
    simp [walkFrom, toENNReal, hs.no_I_last, hs.stop_eq_one s hI (fun h0 => hq.2.1 h0)]
  | succ n ih =>
    rintro ⟨s, k⟩ hq hn
    by_cases hle : L - k ≤ n
    · exact ih _ hq hle
    have hk : k < L := by simp at hle; omega
    have hM : ∑' w, h.toENNReal.walkFrom (.M, k + 1) w = 1 :=
      ih _ ⟨by simpa using hk, by simp, by simp⟩ (by simp at hn ⊢; omega)
    have hD : ∑' w, h.toENNReal.walkFrom (.D, k + 1) w = 1 :=
      ih _ ⟨by simpa using hk, by simp, by simp⟩ (by simp at hn ⊢; omega)
    by_cases hsI : s = .I
    · subst hsI
      exact tsum_walkFrom_I_eq_one hs (hq.2.2 rfl).1 hk hM hD
    · have hnext : ∀ t : ProfileState, t ≠ .I → next (s, k) t = (t, k + 1) := by
        intro t ht; simp [next, ht]
      rw [tsum_walkFrom, hnext .M (by decide), hnext .D (by decide), hM, hD]
      have hsum := toENNReal_sum hs (s := s) hk (fun h0 => hq.2.1 h0)
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        have hI0 : h.toENNReal.trans 0 s .I = 0 := by simp [toENNReal, hs.no_I₀]
        simp only [hI0, zero_mul, walkFrom] at hsum ⊢
        simp only [show (0 : ℕ) ≠ L by omega, ↓reduceIte]
        simpa [add_comm] using hsum
      · have hIk : ∑' w, h.toENNReal.walkFrom (next (s, k) .I) w = 1 := by
          simp only [next, ↓reduceIte]
          have hM' := hM; have hD' := hD
          exact tsum_walkFrom_I_eq_one hs h0 hk hM' hD'
        rw [hIk]
        simp only [walkFrom, show k ≠ L by omega, ↓reduceIte, mul_one, zero_add]
        rw [← hsum]; ring

end Stochastic

/-! ### Visits and prefixes -/

-- The total weight of the prefixes from the begin state that end at `r`: the expected number of
-- visits to `r` once every state is left for the end state with probability one.
private noncomputable def fwd (g : ProfileHMM L α ℝ≥0∞) (r : ProfileState × ℕ) : ℝ≥0∞ :=
  ∑' u, if u.foldl next (.M, 0) = r then g.prefixFrom (.M, 0) u else 0

private theorem foldl_next_fst (q : ProfileState × ℕ) (u : List ProfileState) :
    (u.foldl next q).1 = u.getLast?.getD q.1 := by
  induction u generalizing q with
  | nil => rfl
  | cons t u ih => rw [List.foldl_cons, ih, List.getLast?_cons]; simp [next]

private theorem foldl_next_mem (q : ProfileState × ℕ) {u : List ProfileState} (hu : u ≠ []) :
    u.foldl next q ∈ visitsFrom q u := by
  induction u generalizing q with
  | nil => exact absurd rfl hu
  | cons t u ih =>
    rw [List.foldl_cons, visitsFrom]
    by_cases hu' : u = []
    · subst hu'; simp
    · exact List.mem_cons_of_mem _ (ih _ hu')

private theorem foldl_next_ne_begin {u : List ProfileState} (hu : u ≠ []) :
    u.foldl next (.M, 0) ≠ (.M, 0) := fun he => by
  have := lt_of_mem_visitsFrom (foldl_next_mem (.M, 0) hu) (by rw [he]; decide)
  rw [he] at this
  exact lt_irrefl _ this

private theorem foldl_next_ne_D_zero (u : List ProfileState) : u.foldl next (.M, 0) ≠ (.D, 0) := by
  intro he
  by_cases hu : u = []
  · subst hu; simp at he
  · have := lt_of_mem_visitsFrom (foldl_next_mem (.M, 0) hu) (by rw [he]; decide)
    rw [he] at this
    exact lt_irrefl _ this

private theorem count_cons_visitsFrom (q r : ProfileState × ℕ) (w : List ProfileState) :
    ((q :: visitsFrom q w).count r : ℝ≥0∞) =
      ∑ j ∈ Finset.range (w.length + 1), if (w.take j).foldl next q = r then 1 else 0 := by
  induction w generalizing q with
  | nil => by_cases hq : q = r <;> simp [visitsFrom, hq]
  | cons t w ih =>
    rw [visitsFrom, List.count_cons, Nat.cast_add, ih]
    conv_rhs => rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.foldl_cons, List.take_zero, List.foldl_nil]
    congr 1
    by_cases hq : q = r <;> simp [hq]

private theorem count_visitsFrom_le_one {s : ProfileState} (hs : s ≠ .I) (k : ℕ)
    (q : ProfileState × ℕ) (w : List ProfileState) : (visitsFrom q w).count (s, k) ≤ 1 := by
  induction w generalizing q with
  | nil => simp [visitsFrom]
  | cons t w ih =>
    rw [visitsFrom, List.count_cons]
    by_cases he : next q t = (s, k)
    · rw [he]
      have h0 : (visitsFrom (s, k) w).count (s, k) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        exact lt_irrefl _ (lt_of_mem_visitsFrom hm hs)
      simp [h0]
    · simpa [he] using ih _

private theorem tsum_sum_prefix (g : ProfileHMM L α ℝ≥0∞) (q : ProfileState × ℕ)
    (φ : List ProfileState → List ProfileState → ℝ≥0∞) :
    ∑' w, (∑ j ∈ Finset.range (w.length + 1), φ (w.take j) (w.drop j)) * g.walkFrom q w =
      ∑' u, ∑' v, φ u v * (g.prefixFrom q u * g.walkFrom (u.foldl next q) v) := by
  have hw : ∀ w : List ProfileState,
      (∑ j ∈ Finset.range (w.length + 1), φ (w.take j) (w.drop j)) * g.walkFrom q w =
        ∑ j ∈ Finset.range (w.length + 1),
          (fun u v => φ u v * g.walkFrom q (u ++ v)) (w.take j) (w.drop j) := by
    intro w
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [List.take_append_drop]
  rw [tsum_congr hw, tsum_take_drop (fun u v => φ u v * g.walkFrom q (u ++ v))]
  simp [walkFrom_append]

private theorem tsum_count_mul (g : ProfileHMM L α ℝ≥0∞) {r : ProfileState × ℕ} (hr : r ≠ (.M, 0)) :
    ∑' w, ((visitsFrom (.M, 0) w).count r : ℝ≥0∞) * g.walkFrom (.M, 0) w =
      g.fwd r * ∑' v, g.walkFrom r v := by
  have h1 : ∀ w, ((visitsFrom (.M, 0) w).count r : ℝ≥0∞) =
      (((.M, 0) :: visitsFrom (.M, 0) w).count r : ℝ≥0∞) := by
    intro w; simp [Ne.symm hr]
  simp_rw [h1, count_cons_visitsFrom]
  rw [tsum_sum_prefix g (.M, 0) (fun u _ => if u.foldl next (.M, 0) = r then 1 else 0), fwd,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun u => ?_
  split_ifs with he
  · simp [he, ENNReal.tsum_mul_left]
  · simp

private theorem tsum_ite_mem_mul (g : ProfileHMM L α ℝ≥0∞) {s : ProfileState} (hs : s ≠ .I) {k : ℕ}
    (hk : (s, k) ≠ (.M, 0)) :
    ∑' w, (if (s, k) ∈ visitsFrom (.M, 0) w then g.walkFrom (.M, 0) w else 0) =
      g.fwd (s, k) * ∑' v, g.walkFrom (s, k) v := by
  rw [← tsum_count_mul g hk]
  refine tsum_congr fun w => ?_
  have hle := count_visitsFrom_le_one hs k (.M, 0) w
  split_ifs with hm
  · have : (visitsFrom (.M, 0) w).count (s, k) = 1 :=
      le_antisymm hle (List.count_pos_iff.mpr hm)
    simp [this]
  · simp [List.count_eq_zero.mpr hm]

private theorem foldl_next_ne_of_I (k : ℕ) (u : List ProfileState) :
    u.foldl next (.I, k) ≠ (.M, k) ∧ u.foldl next (.I, k) ≠ (.D, k) := by
  by_cases hu : u = []
  · subst hu; simp
  · have hm := foldl_next_mem (.I, k) hu
    constructor <;> intro he <;> rw [he] at hm <;>
      exact lt_irrefl k (lt_of_mem_visitsFrom hm (by simp))

-- The walk enters node `k` at `M k` or `D k` right after the prefix `u`, and `φ` weighs the
-- rest `v` of the walk.
private noncomputable def entryWith (k : ℕ) (q : ProfileState × ℕ) (φ : List ProfileState → ℝ≥0∞)
    (u v : List ProfileState) : ℝ≥0∞ :=
  (if u.foldl next q = (.M, k) ∨ u.foldl next q = (.D, k) then 1 else 0) * φ v

private theorem sum_entryWith_cons (k : ℕ) (q : ProfileState × ℕ) (φ : List ProfileState → ℝ≥0∞)
    (t : ProfileState) (w : List ProfileState) :
    ∑ j ∈ Finset.range ((t :: w).length + 1),
        entryWith k q φ ((t :: w).take j) ((t :: w).drop j) =
      entryWith k q φ [] (t :: w) +
        ∑ j ∈ Finset.range (w.length + 1), entryWith k (next q t) φ (w.take j) (w.drop j) := by
  rw [List.length_cons, Finset.sum_range_succ', add_comm]
  rfl

private theorem ite_mem_visits_I {k : ℕ} {q : ProfileState × ℕ} (hq : q ≠ (.I, k))
    (w : List ProfileState) :
    (if (.I, k) ∈ visitsFrom q w then 1 else 0 : ℝ≥0∞) =
      ∑ j ∈ Finset.range (w.length + 1),
        entryWith k q (fun v => if v.head? = some .I then 1 else 0) (w.take j) (w.drop j) := by
  induction w generalizing q with
  | nil => simp [visitsFrom, entryWith]
  | cons t w ih =>
    rw [sum_entryWith_cons]
    by_cases hn : next q t = (.I, k)
    · have hz : ∑ j ∈ Finset.range (w.length + 1), entryWith k (next q t)
          (fun v => if v.head? = some .I then 1 else 0) (w.take j) (w.drop j) = 0 := by
        rw [hn]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [entryWith, (foldl_next_ne_of_I k (List.take j w)).1,
          (foldl_next_ne_of_I k (List.take j w)).2]
      rw [hz, add_zero]
      obtain ⟨s', k'⟩ := q
      have hn' := hn
      simp only [next, Prod.mk.injEq] at hn'
      obtain ⟨rfl, hk'⟩ := hn'
      simp only [↓reduceIte] at hk'
      subst hk'
      have hs' : s' ≠ .I := fun h => hq (by rw [h])
      have hqs : s' = .M ∨ s' = .D := by cases s' <;> simp_all
      rcases hqs with h | h <;> subst h <;> simp [visitsFrom, next, entryWith]
    · have h0 : entryWith k q (fun v => if v.head? = some .I then 1 else 0) [] (t :: w) = 0 := by
        simp only [entryWith, List.foldl_nil, List.head?_cons]
        by_cases hqk : q = (.M, k) ∨ q = (.D, k)
        · have : t ≠ .I := by
            rintro rfl
            apply hn
            rcases hqk with rfl | rfl <;> simp [next]
          simp [this]
        · simp [hqk]
      rw [← ih hn, h0, zero_add]
      simp [visitsFrom, Ne.symm hn]

private theorem tsum_ite_mem_mul_I (g : ProfileHMM L α ℝ≥0∞) (k : ℕ) :
    ∑' w, (if (.I, k) ∈ visitsFrom (.M, 0) w then g.walkFrom (.M, 0) w else 0) =
      (g.fwd (.M, k) * g.trans k .M .I + g.fwd (.D, k) * g.trans k .D .I) *
        ∑' v, g.walkFrom (.I, k) v := by
  have hv : ∀ s, ∑' v, (if v.head? = some .I then g.walkFrom (s, k) v else 0) =
      g.trans k s .I * ∑' v, g.walkFrom (.I, k) v := by
    intro s
    rw [tsum_list_profileState]
    simp [walkFrom, next, ENNReal.tsum_mul_left]
  calc ∑' w, (if (.I, k) ∈ visitsFrom (.M, 0) w then g.walkFrom (.M, 0) w else 0)
      = ∑' w, (∑ j ∈ Finset.range (w.length + 1),
          (fun u v : List ProfileState => (if u.foldl next (.M, 0) = (.M, k) ∨
            u.foldl next (.M, 0) = (.D, k) then (1 : ℝ≥0∞) else 0) *
              (if v.head? = some .I then 1 else 0)) (w.take j) (w.drop j)) *
          g.walkFrom (.M, 0) w := by
        refine tsum_congr fun w => ?_
        have := ite_mem_visits_I (k := k) (q := (.M, 0)) (by simp) w
        simp only [entryWith] at this
        rw [← this]
        split_ifs <;> simp
    _ = ∑' u, ∑' v, ((if u.foldl next (.M, 0) = (.M, k) ∨ u.foldl next (.M, 0) = (.D, k)
          then (1 : ℝ≥0∞) else 0) * (if v.head? = some .I then 1 else 0)) *
            (g.prefixFrom (.M, 0) u * g.walkFrom (u.foldl next (.M, 0)) v) :=
        tsum_sum_prefix g (.M, 0) (fun u v => (if u.foldl next (.M, 0) = (.M, k) ∨
          u.foldl next (.M, 0) = (.D, k) then (1 : ℝ≥0∞) else 0) *
            (if v.head? = some .I then 1 else 0))
    _ = ∑' u, ((if u.foldl next (.M, 0) = (.M, k) then g.prefixFrom (.M, 0) u else 0) *
          g.trans k .M .I + (if u.foldl next (.M, 0) = (.D, k) then g.prefixFrom (.M, 0) u
            else 0) * g.trans k .D .I) * ∑' v, g.walkFrom (.I, k) v := by
        refine tsum_congr fun u => ?_
        have hrw : ∀ v, ((if u.foldl next (.M, 0) = (.M, k) ∨ u.foldl next (.M, 0) = (.D, k)
            then (1 : ℝ≥0∞) else 0) * (if v.head? = some .I then 1 else 0)) *
              (g.prefixFrom (.M, 0) u * g.walkFrom (u.foldl next (.M, 0)) v) =
            (if u.foldl next (.M, 0) = (.M, k) ∨ u.foldl next (.M, 0) = (.D, k)
              then g.prefixFrom (.M, 0) u else 0) *
              ((if v.head? = some .I then 1 else 0) * g.walkFrom (u.foldl next (.M, 0)) v) := by
          intro v; split_ifs <;> simp [mul_comm]
        simp_rw [hrw]
        rw [ENNReal.tsum_mul_left]
        by_cases hM : u.foldl next (.M, 0) = (.M, k)
        · simp [hM, hv]; ring
        · by_cases hD : u.foldl next (.M, 0) = (.D, k)
          · simp [hD, hv]; ring
          · simp [hM, hD]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, tsum_add, ENNReal.tsum_mul_right,
          ENNReal.tsum_mul_right, fwd, fwd]

private theorem tsum_list_snoc (f : List ProfileState → ℝ≥0∞) :
    ∑' u, f u = f [] + (∑' u, f (u ++ [.M]) + ∑' u, f (u ++ [.I]) + ∑' u, f (u ++ [.D])) := by
  let e : List ProfileState ≃ List ProfileState :=
    ⟨List.reverse, List.reverse, List.reverse_reverse, List.reverse_reverse⟩
  have he : ∀ F : List ProfileState → ℝ≥0∞, ∑' u : List ProfileState, F u.reverse = ∑' u, F u :=
    fun F => e.tsum_eq F
  rw [← he f, tsum_list_profileState]
  simp only [List.reverse_nil, List.reverse_cons]
  rw [he (fun u : List ProfileState => f (u ++ [ProfileState.M])),
    he (fun u : List ProfileState => f (u ++ [ProfileState.I])),
    he (fun u : List ProfileState => f (u ++ [ProfileState.D]))]

private theorem fwd_begin (g : ProfileHMM L α ℝ≥0∞) : g.fwd (.M, 0) = 1 := by
  rw [fwd, tsum_eq_single []]
  · simp [prefixFrom]
  · intro u hu; simp [foldl_next_ne_begin hu]

private theorem fwd_D_zero (g : ProfileHMM L α ℝ≥0∞) : g.fwd (.D, 0) = 0 := by
  simp [fwd, foldl_next_ne_D_zero]

private theorem fwd_succ (g : ProfileHMM L α ℝ≥0∞) {s : ProfileState} (hs : s ≠ .I) (k : ℕ) :
    g.fwd (s, k + 1) = g.fwd (.M, k) * g.trans k .M s + g.fwd (.I, k) * g.trans k .I s +
      g.fwd (.D, k) * g.trans k .D s := by
  have hsplit : ∀ t : ProfileState, ∑' u : List ProfileState,
      (if (u ++ [t]).foldl next (.M, 0) = (s, k + 1) then g.prefixFrom (.M, 0) (u ++ [t])
        else 0) =
      if t = s then ∑' u : List ProfileState,
        ((if u.foldl next (.M, 0) = (.M, k) then g.prefixFrom (.M, 0) u else 0) * g.trans k .M s +
          (if u.foldl next (.M, 0) = (.I, k) then g.prefixFrom (.M, 0) u else 0) *
            g.trans k .I s +
          (if u.foldl next (.M, 0) = (.D, k) then g.prefixFrom (.M, 0) u else 0) *
            g.trans k .D s)
      else 0 := by
    intro t
    split_ifs with hts
    · subst hts
      refine tsum_congr fun u => ?_
      rw [prefixFrom_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, prefixFrom, mul_one]
      generalize u.foldl next (.M, 0) = q'
      obtain ⟨s', k'⟩ := q'
      cases s' <;> by_cases hk : k' = k <;> simp [next, hs, hk]
    · refine (tsum_congr fun u => ?_).trans tsum_zero
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, next, Prod.mk.injEq]
      simp [hts]
  have hX : ∑' u : List ProfileState,
      ((if u.foldl next (.M, 0) = (.M, k) then g.prefixFrom (.M, 0) u else 0) * g.trans k .M s +
        (if u.foldl next (.M, 0) = (.I, k) then g.prefixFrom (.M, 0) u else 0) * g.trans k .I s +
        (if u.foldl next (.M, 0) = (.D, k) then g.prefixFrom (.M, 0) u else 0) * g.trans k .D s) =
      g.fwd (.M, k) * g.trans k .M s + g.fwd (.I, k) * g.trans k .I s +
        g.fwd (.D, k) * g.trans k .D s := by
    rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
      ENNReal.tsum_mul_right]
    rfl
  conv_lhs => rw [fwd, tsum_list_snoc, hsplit, hsplit, hsplit]
  rw [← hX]
  cases s
  · simp
  · exact absurd rfl hs
  · simp

/-! ### Insert states -/

private theorem tsum_append_replicate {β : Type*} [DecidableEq β] (c : β) (f : List β → ℝ≥0∞) :
    ∑' u, f u = ∑' n : ℕ, ∑' u : List β,
      (if u.getLast? = some c then 0 else f (u ++ List.replicate n c)) := by
  let e : List β ≃ List β :=
    ⟨List.reverse, List.reverse, List.reverse_reverse, List.reverse_reverse⟩
  have he : ∀ F : List β → ℝ≥0∞, ∑' u : List β, F u.reverse = ∑' u, F u :=
    fun F => e.tsum_eq F
  rw [← he f, tsum_replicate_append c (fun u => f u.reverse)]
  refine tsum_congr fun n => ?_
  conv_rhs => rw [← he]
  refine tsum_congr fun u => ?_
  simp [List.reverse_append, List.reverse_replicate, List.getLast?_reverse]

private theorem foldl_next_replicate_succ (q : ProfileState × ℕ) (n : ℕ) :
    (List.replicate (n + 1) ProfileState.I).foldl next q = (.I, q.2) := by
  rw [List.replicate_succ, List.foldl_cons, show next q .I = (.I, q.2) by simp [next],
    foldl_next_replicate_I]

private theorem prefixFrom_replicate_succ [Semiring R] (h : ProfileHMM L α R) (q : ProfileState × ℕ)
    (n : ℕ) :
    h.prefixFrom q (List.replicate (n + 1) .I) = h.trans q.2 q.1 .I * h.trans q.2 .I .I ^ n := by
  rw [List.replicate_succ, prefixFrom, show next q .I = (.I, q.2) by simp [next],
    prefixFrom_replicate_I]

private theorem getLast?_eq_some_I_iff (u : List ProfileState) :
    u.getLast? = some .I ↔ (u.foldl next (.M, 0)).1 = .I := by
  rw [foldl_next_fst]
  cases u.getLast? <;> simp

private theorem fwd_I (g : ProfileHMM L α ℝ≥0∞) (k : ℕ) :
    g.fwd (.I, k) = (1 - g.trans k .I .I)⁻¹ *
      (g.fwd (.M, k) * g.trans k .M .I + g.fwd (.D, k) * g.trans k .D .I) := by
  let G : ℕ → ℝ≥0∞ := fun n => ∑' u : List ProfileState,
    (if u.getLast? = some ProfileState.I then 0 else
      if (u ++ List.replicate n ProfileState.I).foldl next (.M, 0) = (.I, k) then
        g.prefixFrom (.M, 0) (u ++ List.replicate n ProfileState.I) else 0)
  have hG0 : G 0 = 0 := by
    refine (tsum_congr fun u => ?_).trans tsum_zero
    by_cases h1 : u.getLast? = some .I
    · simp [h1]
    · have h2 : u.foldl next (.M, 0) ≠ (.I, k) := fun he =>
        h1 ((getLast?_eq_some_I_iff u).mpr (by rw [he]))
      simp [h1, h2]
  have hGs : ∀ m, G (m + 1) = g.trans k .I .I ^ m *
      (g.fwd (.M, k) * g.trans k .M .I + g.fwd (.D, k) * g.trans k .D .I) := by
    intro m
    have hterm : ∀ u : List ProfileState, (if u.getLast? = some ProfileState.I then 0 else
        if (u ++ List.replicate (m + 1) ProfileState.I).foldl next (.M, 0) = (.I, k) then
          g.prefixFrom (.M, 0) (u ++ List.replicate (m + 1) ProfileState.I) else 0) =
        g.trans k .I .I ^ m *
          ((if u.foldl next (.M, 0) = (.M, k) then g.prefixFrom (.M, 0) u else 0) *
              g.trans k .M .I +
            (if u.foldl next (.M, 0) = (.D, k) then g.prefixFrom (.M, 0) u else 0) *
              g.trans k .D .I) := by
      intro u
      simp only [getLast?_eq_some_I_iff]
      rw [List.foldl_append, foldl_next_replicate_succ, prefixFrom_append,
        prefixFrom_replicate_succ]
      generalize u.foldl next (.M, 0) = q
      obtain ⟨s', k'⟩ := q
      cases s' <;> by_cases hk : k' = k <;> simp [hk] <;> ring
    change ∑' u, _ = _
    rw [tsum_congr hterm, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right,
      ENNReal.tsum_mul_right]
    rfl
  have hshift : ∑' n, G n = ∑' m, G (m + 1) := by
    refine (Nat.succ_injective.tsum_eq (f := G) ?_).symm
    intro n hn
    cases n with
    | zero => exact absurd hG0 hn
    | succ m => exact ⟨m, rfl⟩
  rw [fwd, tsum_append_replicate .I]
  change ∑' n, G n = _
  rw [hshift]
  simp only [hGs, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

/-! ### Visited states -/

private theorem isState_begin : IsState L (.M, 0) :=
  ⟨Nat.zero_le _, fun _ => rfl, fun h => by cases h⟩

private theorem isState_of_mem_visitsFrom {h : ProfileHMM L α ℝ} (hs : h.IsStochastic)
    {q : ProfileState × ℕ} (hq : IsState L q) {w : List ProfileState}
    (hw : h.toENNReal.walkFrom q w ≠ 0) : ∀ r ∈ visitsFrom q w, IsState L r := by
  induction w generalizing q with
  | nil => simp [visitsFrom]
  | cons t w ih =>
    simp only [walkFrom] at hw
    have ht : h.toENNReal.trans q.2 q.1 t ≠ 0 := left_ne_zero_of_mul hw
    have hw' : h.toENNReal.walkFrom (next q t) w ≠ 0 := right_ne_zero_of_mul hw
    have hn : IsState L (next q t) := by
      rcases isState_next_or hs hq t with hn | h0 | hlt
      · exact hn
      · exact absurd (by simp [toENNReal, h0]) ht
      · exact absurd (walkFrom_eq_zero_of_lt _ hlt w) hw'
    intro r hr
    simp only [visitsFrom, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hn
    · exact ih hn hw' r hr

private theorem map_fst_visitsFrom (q : ProfileState × ℕ) (w : List ProfileState) :
    (visitsFrom q w).map Prod.fst = w := by
  induction w generalizing q with
  | nil => rfl
  | cons t w ih => simp [visitsFrom, ih, next]

private theorem count_map_fst_eq_sum (l : List (ProfileState × ℕ)) (s : ProfileState) (S : Finset ℕ)
    (hl : ∀ r ∈ l, r.1 = s → r.2 ∈ S) :
    (l.map Prod.fst).count s = ∑ k ∈ S, l.count (s, k) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.map_cons, List.count_cons, ih (fun r' hr' => hl r' (List.mem_cons_of_mem _ hr'))]
    simp only [List.count_cons, Finset.sum_add_distrib]
    congr 1
    obtain ⟨s', k'⟩ := r
    by_cases hs : s' = s
    · subst hs
      have hk : k' ∈ S := hl (s', k') (by simp) rfl
      simp [hk]
    · simp [hs]

section Stochastic

variable {h : ProfileHMM L α ℝ} (hs : h.IsStochastic)
include hs

private theorem tsum_length_mul :
    ∑' w, ((w.count .M + w.count .I : ℕ) : ℝ≥0∞) * h.toENNReal.walkFrom (.M, 0) w =
      ∑ k ∈ Finset.Icc 1 L, h.toENNReal.fwd (.M, k) +
        ∑ k ∈ Finset.Icc 1 (L - 1), h.toENNReal.fwd (.I, k) := by
  have hw : ∀ w : List ProfileState,
      ((w.count .M + w.count .I : ℕ) : ℝ≥0∞) * h.toENNReal.walkFrom (.M, 0) w =
        ∑ k ∈ Finset.Icc 1 L, ((visitsFrom (.M, 0) w).count (.M, k) : ℝ≥0∞) *
            h.toENNReal.walkFrom (.M, 0) w +
          ∑ k ∈ Finset.Icc 1 (L - 1), ((visitsFrom (.M, 0) w).count (.I, k) : ℝ≥0∞) *
            h.toENNReal.walkFrom (.M, 0) w := by
    intro w
    by_cases h0 : h.toENNReal.walkFrom (.M, 0) w = 0
    · simp [h0]
    · have hp := isState_of_mem_visitsFrom hs isState_begin h0
      have hM := count_map_fst_eq_sum (visitsFrom (.M, 0) w) .M (Finset.Icc 1 L)
        (fun r hr h1 => by
          have h2 := lt_of_mem_visitsFrom hr (by rw [h1]; decide)
          have h3 := (hp r hr).1
          simp only [Finset.mem_Icc]; simp at h2; omega)
      have hI := count_map_fst_eq_sum (visitsFrom (.M, 0) w) .I (Finset.Icc 1 (L - 1))
        (fun r hr h1 => by
          have h2 := (hp r hr).2.2 h1
          simp only [Finset.mem_Icc]; omega)
      rw [map_fst_visitsFrom] at hM hI
      rw [hM, hI, ← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      push_cast
      rfl
  rw [tsum_congr hw, tsum_add, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable),
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [tsum_count_mul _ (by simp; omega),
      tsum_walkFrom_eq_one hs ⟨hk.2, by omega, by simp⟩, mul_one]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [tsum_count_mul _ (by simp),
      tsum_walkFrom_eq_one hs ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩, mul_one]

private theorem fwd_I_zero : h.toENNReal.fwd (.I, 0) = 0 := by
  rw [fwd_I, fwd_begin, fwd_D_zero]
  simp [toENNReal, hs.no_I₀]

private theorem fwd_M_add_fwd_D {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    h.toENNReal.fwd (.M, k) + h.toENNReal.fwd (.D, k) = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [fwd_succ _ (by decide) k, fwd_succ _ (by decide) k]
    have hrow := toENNReal_sum hs (s := .M) (k := k) (by omega)
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [fwd_begin, fwd_D_zero, fwd_I_zero hs]
      have hI0 : h.toENNReal.trans 0 .M .I = 0 := by simp [toENNReal, hs.no_I₀]
      rw [hI0, add_zero] at hrow
      simpa using hrow (fun _ => rfl)
    · have ih' := ih hk0 (by omega)
      have hrowM := toENNReal_sum hs (s := .M) (k := k) (by omega) (fun h0 => by omega)
      have hrowD := toENNReal_sum hs (s := .D) (k := k) (by omega) (fun h0 => by omega)
      have hexit := toENNReal_exit_I hs hk0 (by omega)
      have hinv := inv_one_sub_mul_one_sub hs hk0 (show k < L by omega)
      rw [fwd_I]
      set M := h.toENNReal.fwd (.M, k)
      set D := h.toENNReal.fwd (.D, k)
      set c := (1 - h.toENNReal.trans k .I .I)⁻¹
      have key : c * (h.toENNReal.trans k .I .M + h.toENNReal.trans k .I .D) = 1 := by
        rw [hexit, hinv]
      calc _ = M * h.toENNReal.trans k .M .M + M * h.toENNReal.trans k .M .D +
              D * h.toENNReal.trans k .D .M + D * h.toENNReal.trans k .D .D +
              (M * h.toENNReal.trans k .M .I + D * h.toENNReal.trans k .D .I) *
                (c * (h.toENNReal.trans k .I .M + h.toENNReal.trans k .I .D)) := by ring
        _ = M * (h.toENNReal.trans k .M .M + h.toENNReal.trans k .M .D +
                h.toENNReal.trans k .M .I) +
              D * (h.toENNReal.trans k .D .M + h.toENNReal.trans k .D .D +
                h.toENNReal.trans k .D .I) := by rw [key]; ring
        _ = 1 := by rw [hrowM, hrowD, mul_one, mul_one, ih']

end Stochastic

/-! ### Real values -/

private theorem trans_toENNReal_ne_top (h : ProfileHMM L α ℝ) (k : ℕ) (s t : ProfileState) :
    h.toENNReal.trans k s t ≠ ∞ :=
  ENNReal.ofReal_ne_top

section Stochastic

variable {h : ProfileHMM L α ℝ} (hs : h.IsStochastic)
include hs

private theorem walkProb_eq_toReal (w : List ProfileState) :
    h.walkProb w = (h.toENNReal.walkFrom (.M, 0) w).toReal := by
  obtain ⟨h0, h1⟩ := walkFrom_toENNReal hs isState_begin w
  rw [← h1, ENNReal.toReal_ofReal h0]
  rfl

private theorem walkFrom_begin_ne_top (w : List ProfileState) :
    h.toENNReal.walkFrom (.M, 0) w ≠ ∞ := by
  rw [← (walkFrom_toENNReal hs isState_begin w).2]
  exact ENNReal.ofReal_ne_top

private theorem tsum_mul_walkProb (c : List ProfileState → ℝ≥0∞) (hc : ∀ w, c w ≠ ∞) :
    ∑' w, (c w).toReal * h.walkProb w =
      (∑' w, c w * h.toENNReal.walkFrom (.M, 0) w).toReal := by
  rw [ENNReal.tsum_toReal_eq (fun w => ENNReal.mul_ne_top (hc w) (walkFrom_begin_ne_top hs w))]
  refine tsum_congr fun w => ?_
  rw [ENNReal.toReal_mul, walkProb_eq_toReal hs]

private theorem hasSum_walkProb : HasSum h.walkProb 1 := by
  have h1 := tsum_walkFrom_eq_one hs (isState_begin (L := L))
  have hsum : Summable fun w => (h.toENNReal.walkFrom (.M, 0) w).toReal :=
    ENNReal.summable_toReal (by rw [h1]; exact ENNReal.one_ne_top)
  rw [show h.walkProb = fun w => (h.toENNReal.walkFrom (.M, 0) w).toReal from
    funext (walkProb_eq_toReal hs)]
  refine hsum.hasSum_iff.mpr ?_
  rw [← ENNReal.tsum_toReal_eq (walkFrom_begin_ne_top hs), h1, ENNReal.toReal_one]

private theorem hit_eq_tsum (s : ProfileState) (i : ℕ) :
    h.hit s i = (∑' w, if (s, i) ∈ visitsFrom (.M, 0) w then
      h.toENNReal.walkFrom (.M, 0) w else 0).toReal := by
  calc h.hit s i = ∑' w, ((if (s, i) ∈ visitsFrom (.M, 0) w then (1 : ℝ≥0∞) else 0)).toReal *
        h.walkProb w := tsum_congr fun w => by split_ifs <;> simp
    _ = (∑' w, (if (s, i) ∈ visitsFrom (.M, 0) w then (1 : ℝ≥0∞) else 0) *
        h.toENNReal.walkFrom (.M, 0) w).toReal :=
        tsum_mul_walkProb hs _ (fun w => by split_ifs <;> simp)
    _ = _ := by congr 1; exact tsum_congr fun w => by split_ifs <;> simp

private theorem contrib_eq_tsum (s : ProfileState) (i : ℕ) :
    h.contrib s i =
      (∑' w, (letters s i w : ℝ≥0∞) * h.toENNReal.walkFrom (.M, 0) w).toReal :=
  (tsum_congr fun w => by simp).trans
    (tsum_mul_walkProb hs _ (fun w => ENNReal.natCast_ne_top _))

private theorem expectedLength_eq_tsum :
    h.expectedLength = (∑' w, ((w.count .M + w.count .I : ℕ) : ℝ≥0∞) *
      h.toENNReal.walkFrom (.M, 0) w).toReal :=
  (tsum_congr fun w => by rw [ENNReal.toReal_natCast]).trans
    (tsum_mul_walkProb hs _ (fun w => ENNReal.natCast_ne_top _))

private theorem toReal_trans {k : ℕ} {s : ProfileState} (t : ProfileState) (hk : k < L)
    (h0 : k = 0 → s = .M) : (h.toENNReal.trans k s t).toReal = h.trans k s t :=
  ENNReal.toReal_ofReal (hs.nonneg k hk s t h0)

private theorem fwd_M_ne_top {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) : h.toENNReal.fwd (.M, k) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (fwd_M_add_fwd_D hs hk1 hkL ▸ le_self_add)

private theorem fwd_D_ne_top {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) : h.toENNReal.fwd (.D, k) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (fwd_M_add_fwd_D hs hk1 hkL ▸ le_add_self)

private theorem entry_I_ne_top {k : ℕ} (hk0 : 0 < k) (hkL : k < L) :
    h.toENNReal.fwd (.M, k) * h.toENNReal.trans k .M .I +
      h.toENNReal.fwd (.D, k) * h.toENNReal.trans k .D .I ≠ ∞ :=
  ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (fwd_M_ne_top hs hk0 hkL.le) ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top (fwd_D_ne_top hs hk0 hkL.le) ENNReal.ofReal_ne_top⟩

private theorem fwd_I_ne_top {k : ℕ} (hk0 : 0 < k) (hkL : k < L) : h.toENNReal.fwd (.I, k) ≠ ∞ := by
  rw [fwd_I]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr
    (tsub_pos_iff_lt.mpr (toENNReal_self_lt_one hs hk0 hkL)).ne') (entry_I_ne_top hs hk0 hkL)

private theorem hit_M_eq {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    h.hit .M k = (h.toENNReal.fwd (.M, k)).toReal := by
  rw [hit_eq_tsum hs, tsum_ite_mem_mul _ (by decide)
    (by simp only [ne_eq, Prod.mk.injEq, true_and]; omega),
    tsum_walkFrom_eq_one hs ⟨hkL, by omega, by simp⟩, mul_one]

private theorem hit_D_eq {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    h.hit .D k = (h.toENNReal.fwd (.D, k)).toReal := by
  rw [hit_eq_tsum hs, tsum_ite_mem_mul _ (by decide) (by simp),
    tsum_walkFrom_eq_one hs ⟨hkL, by omega, by simp⟩, mul_one]

private theorem hit_I_eq {k : ℕ} (hk0 : 0 < k) (hkL : k < L) :
    h.hit .I k = (h.toENNReal.fwd (.M, k) * h.toENNReal.trans k .M .I +
      h.toENNReal.fwd (.D, k) * h.toENNReal.trans k .D .I).toReal := by
  rw [hit_eq_tsum hs, tsum_ite_mem_mul_I _ k,
    tsum_walkFrom_eq_one hs ⟨hkL.le, by omega, fun _ => ⟨hk0, hkL⟩⟩, mul_one]

private theorem contrib_eq_fwd {s : ProfileState} (hsD : s ≠ .D) {k : ℕ} (hk : (s, k) ≠ (.M, 0))
    (hp : IsState L (s, k)) : h.contrib s k = (h.toENNReal.fwd (s, k)).toReal := by
  rw [contrib_eq_tsum hs]
  simp only [letters, hsD, ↓reduceIte]
  rw [tsum_count_mul _ hk, tsum_walkFrom_eq_one hs hp, mul_one]

private theorem hit_M_add_hit_D {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    h.hit .M k + h.hit .D k = 1 := by
  rw [hit_M_eq hs hk1 hkL, hit_D_eq hs hk1 hkL,
    ← ENNReal.toReal_add (fwd_M_ne_top hs hk1 hkL) (fwd_D_ne_top hs hk1 hkL),
    fwd_M_add_fwd_D hs hk1 hkL, ENNReal.toReal_one]

private theorem hit_I_eq_add {k : ℕ} (hk0 : 0 < k) (hkL : k < L) :
    h.hit .I k = h.hit .M k * h.trans k .M .I + h.hit .D k * h.trans k .D .I := by
  rw [hit_I_eq hs hk0 hkL, ENNReal.toReal_add
      (ENNReal.mul_ne_top (fwd_M_ne_top hs hk0 hkL.le) (trans_toENNReal_ne_top h k .M .I))
      (ENNReal.mul_ne_top (fwd_D_ne_top hs hk0 hkL.le) (trans_toENNReal_ne_top h k .D .I)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← hit_M_eq hs hk0 hkL.le, ← hit_D_eq hs hk0 hkL.le,
    toReal_trans hs _ hkL (by omega), toReal_trans hs _ hkL (by omega)]

private theorem contrib_M_eq {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) : h.contrib .M k = h.hit .M k := by
  rw [contrib_eq_fwd hs (by decide) (by simp only [ne_eq, Prod.mk.injEq, true_and]; omega)
    ⟨hkL, by omega, by simp⟩, hit_M_eq hs hk1 hkL]

omit hs in
private theorem contrib_D_eq (k : ℕ) : h.contrib .D k = 0 := by
  simp [contrib, letters]

private theorem contrib_I_eq {k : ℕ} (hk0 : 0 < k) (hkL : k < L) :
    h.contrib .I k = h.hit .I k / (1 - h.trans k .I .I) := by
  rw [contrib_eq_fwd hs (by decide) (by simp) ⟨hkL.le, by omega, fun _ => ⟨hk0, hkL⟩⟩, fwd_I,
    ENNReal.toReal_mul, ← hit_I_eq hs hk0 hkL, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (toENNReal_self_lt_one hs hk0 hkL).le ENNReal.one_ne_top,
    ENNReal.toReal_one, toReal_trans hs _ hkL (by omega), div_eq_inv_mul]

private theorem hit_le_contrib_I {k : ℕ} (hk0 : 0 < k) (hkL : k < L) :
    h.hit .I k ≤ h.contrib .I k := by
  rw [contrib_I_eq hs hk0 hkL]
  refine le_div_self ?_ (sub_pos.mpr (hs.self_lt_one k hk0 hkL)) ?_
  · rw [hit_I_eq hs hk0 hkL]; exact ENNReal.toReal_nonneg
  · linarith [hs.nonneg k hkL .I .I (by omega)]

private theorem hit_M_one (hL : 0 < L) : h.hit .M 1 = h.trans 0 .M .M := by
  rw [hit_M_eq hs le_rfl hL, fwd_succ _ (by decide) 0, fwd_begin, fwd_I_zero hs, fwd_D_zero]
  simp [toENNReal, ENNReal.toReal_ofReal (hs.nonneg 0 hL .M .M (fun _ => rfl))]

private theorem hit_M_succ {k : ℕ} (hk0 : 0 < k) (hkL : k < L) :
    h.hit .M (k + 1) = h.hit .M k * h.trans k .M .M + h.hit .D k * h.trans k .D .M +
      h.hit .I k * (h.trans k .I .M / (1 - h.trans k .I .I)) := by
  have hc : (h.toENNReal.fwd (.I, k)).toReal = h.hit .I k / (1 - h.trans k .I .I) := by
    rw [← contrib_I_eq hs hk0 hkL,
      contrib_eq_fwd hs (by decide) (by simp) ⟨hkL.le, by omega, fun _ => ⟨hk0, hkL⟩⟩]
  rw [hit_M_eq hs (by omega) hkL, fwd_succ _ (by decide) k, ENNReal.toReal_add, ENNReal.toReal_add,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, hc, ← hit_M_eq hs hk0 hkL.le,
    ← hit_D_eq hs hk0 hkL.le, toReal_trans hs _ hkL (by omega), toReal_trans hs _ hkL (by omega),
    toReal_trans hs _ hkL (by omega)]
  · ring
  all_goals first
    | exact ENNReal.mul_ne_top (fwd_M_ne_top hs hk0 hkL.le) ENNReal.ofReal_ne_top
    | exact ENNReal.mul_ne_top (fwd_I_ne_top hs hk0 hkL) ENNReal.ofReal_ne_top
    | exact ENNReal.mul_ne_top (fwd_D_ne_top hs hk0 hkL.le) ENNReal.ofReal_ne_top
    | exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.mul_ne_top (fwd_M_ne_top hs hk0 hkL.le) ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top (fwd_I_ne_top hs hk0 hkL) ENNReal.ofReal_ne_top⟩

private theorem expectedLength_eq_sum :
    h.expectedLength = ∑ k ∈ Finset.Icc 1 L, h.contrib .M k +
      ∑ k ∈ Finset.Icc 1 (L - 1), h.contrib .I k := by
  have hM : ∀ k ∈ Finset.Icc 1 L, h.toENNReal.fwd (.M, k) ≠ ∞ := fun k hk => by
    simp only [Finset.mem_Icc] at hk; exact fwd_M_ne_top hs hk.1 hk.2
  have hI : ∀ k ∈ Finset.Icc 1 (L - 1), h.toENNReal.fwd (.I, k) ≠ ∞ := fun k hk => by
    simp only [Finset.mem_Icc] at hk; exact fwd_I_ne_top hs (by omega) (by omega)
  rw [expectedLength_eq_tsum hs, tsum_length_mul hs,
    ENNReal.toReal_add (ENNReal.sum_ne_top.mpr hM) (ENNReal.sum_ne_top.mpr hI),
    ENNReal.toReal_sum hM, ENNReal.toReal_sum hI]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [contrib_eq_fwd hs (by decide) (by simp only [ne_eq, Prod.mk.injEq, true_and]; omega)
      ⟨hk.2, by omega, by simp⟩]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [contrib_eq_fwd hs (by decide) (by simp) ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩]

end Stochastic

/-! ### The number of letters an insert state emits -/

-- The number of insert moves at the start of `w`.
private def runLen : List ProfileState → ℕ
  | [] => 0
  | t :: w => if t = .I then runLen w + 1 else 0

private theorem runLen_replicate_append {v : List ProfileState} (hv : v.head? ≠ some .I) (m : ℕ) :
    runLen (List.replicate m .I ++ v) = m := by
  induction m with
  | zero =>
    cases v with
    | nil => rfl
    | cons t v => simp only [List.head?_cons, ne_eq, Option.some.injEq] at hv; simp [runLen, hv]
  | succ m ih => simp [List.replicate_succ, runLen, ih]

private theorem count_visitsFrom_I (k : ℕ) (w : List ProfileState) :
    (visitsFrom (.I, k) w).count (.I, k) = runLen w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [visitsFrom, List.count_cons]
    by_cases ht : t = .I
    · subst ht
      rw [show next (.I, k) .I = (.I, k) by simp [next], ih]
      simp [runLen]
    · have h0 : (visitsFrom (next (.I, k) t) w).count (.I, k) = 0 := by
        rw [List.count_eq_zero]
        intro hm
        have := le_of_mem_visitsFrom hm
        simp [next, ht] at this
      rw [h0]
      simp [runLen, ht, next]

private theorem ite_count_visits_I {k n : ℕ} {q : ProfileState × ℕ} (hq : q ≠ (.I, k))
    (w : List ProfileState) :
    (if (visitsFrom q w).count (.I, k) = n + 1 then 1 else 0 : ℝ≥0∞) =
      ∑ j ∈ Finset.range (w.length + 1),
        entryWith k q (fun v => if runLen v = n + 1 then 1 else 0) (w.take j) (w.drop j) := by
  induction w generalizing q with
  | nil => simp [visitsFrom, entryWith, runLen]
  | cons t w ih =>
    rw [sum_entryWith_cons]
    by_cases hn : next q t = (.I, k)
    · have hz : ∑ j ∈ Finset.range (w.length + 1),
          entryWith k (next q t) (fun v => if runLen v = n + 1 then 1 else 0)
            (w.take j) (w.drop j) = 0 := by
        rw [hn]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [entryWith, (foldl_next_ne_of_I k (List.take j w)).1,
          (foldl_next_ne_of_I k (List.take j w)).2]
      rw [hz, add_zero]
      obtain ⟨s', k'⟩ := q
      have hn' := hn
      simp only [next, Prod.mk.injEq] at hn'
      obtain ⟨rfl, hk'⟩ := hn'
      simp only [↓reduceIte] at hk'
      subst hk'
      have hs' : s' ≠ .I := fun h => hq (by rw [h])
      have hqs : s' = .M ∨ s' = .D := by cases s' <;> simp_all
      rw [visitsFrom, hn, List.count_cons, count_visitsFrom_I]
      rcases hqs with h | h <;> subst h <;> simp [entryWith, runLen]
    · have h0 : entryWith k q (fun v => if runLen v = n + 1 then 1 else 0) [] (t :: w) = 0 := by
        simp only [entryWith, List.foldl_nil]
        by_cases hqk : q = (.M, k) ∨ q = (.D, k)
        · have : t ≠ .I := by
            rintro rfl
            apply hn
            rcases hqk with rfl | rfl <;> simp [next]
          simp [runLen, this]
        · simp [hqk]
      rw [← ih hn, h0, zero_add, visitsFrom, List.count_cons]
      simp [hn]

private theorem tsum_runLen (g : ProfileHMM L α ℝ≥0∞) (s : ProfileState) {k : ℕ} (hk : k ≠ L)
    (n : ℕ) :
    ∑' v, (if runLen v = n + 1 then (1 : ℝ≥0∞) else 0) * g.walkFrom (s, k) v =
      g.trans k s .I * g.trans k .I .I ^ n *
        (g.trans k .I .M * ∑' w, g.walkFrom (.M, k + 1) w +
          g.trans k .I .D * ∑' w, g.walkFrom (.D, k + 1) w) := by
  rw [tsum_replicate_append .I, ← tsum_walkFrom_I_exit g hk]
  have hm : ∀ m, ∑' v : List ProfileState, (if v.head? = some .I then 0 else
      (if runLen (List.replicate m .I ++ v) = n + 1 then (1 : ℝ≥0∞) else 0) *
        g.walkFrom (s, k) (List.replicate m .I ++ v)) =
      if m = n + 1 then g.trans k s .I * g.trans k .I .I ^ n *
        ∑' v, (if v.head? = some .I then 0 else g.walkFrom (.I, k) v) else 0 := by
    intro m
    split_ifs with hmn
    · subst hmn
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun v => ?_
      by_cases hv : v.head? = some .I
      · simp [hv]
      · rw [runLen_replicate_append hv, walkFrom_append, prefixFrom_replicate_succ,
          foldl_next_replicate_succ]
        simp [hv]
    · refine (tsum_congr fun v => ?_).trans tsum_zero
      by_cases hv : v.head? = some .I
      · simp [hv]
      · simp [hv, runLen_replicate_append hv, hmn]
  rw [tsum_congr hm, tsum_ite_eq]

section Stochastic

variable {h : ProfileHMM L α ℝ} (hs : h.IsStochastic)
include hs

private theorem tsum_count_I_eq_succ {k : ℕ} (hk0 : 0 < k) (hkL : k < L) (n : ℕ) :
    ∑' w, (if (visitsFrom (.M, 0) w).count (.I, k) = n + 1 then
        h.toENNReal.walkFrom (.M, 0) w else 0) =
      (h.toENNReal.fwd (.M, k) * h.toENNReal.trans k .M .I +
        h.toENNReal.fwd (.D, k) * h.toENNReal.trans k .D .I) *
          (h.toENNReal.trans k .I .I ^ n * (1 - h.toENNReal.trans k .I .I)) := by
  have hexit : h.toENNReal.trans k .I .M * ∑' w, h.toENNReal.walkFrom (.M, k + 1) w +
      h.toENNReal.trans k .I .D * ∑' w, h.toENNReal.walkFrom (.D, k + 1) w =
        1 - h.toENNReal.trans k .I .I := by
    rw [tsum_walkFrom_eq_one hs ⟨by omega, by omega, by simp⟩,
      tsum_walkFrom_eq_one hs ⟨by omega, by omega, by simp⟩, mul_one, mul_one,
      toENNReal_exit_I hs hk0 hkL]
  let φ : List ProfileState → ℝ≥0∞ := fun v => if runLen v = n + 1 then 1 else 0
  calc ∑' w, (if (visitsFrom (.M, 0) w).count (.I, k) = n + 1 then
        h.toENNReal.walkFrom (.M, 0) w else 0)
      = ∑' w, (∑ j ∈ Finset.range (w.length + 1), entryWith k (.M, 0) φ (w.take j) (w.drop j)) *
          h.toENNReal.walkFrom (.M, 0) w := by
        refine tsum_congr fun w => ?_
        rw [← ite_count_visits_I (by simp) w]
        split_ifs <;> simp
    _ = ∑' u, ∑' v, entryWith k (.M, 0) φ u v *
          (h.toENNReal.prefixFrom (.M, 0) u *
            h.toENNReal.walkFrom (u.foldl next (.M, 0)) v) := tsum_sum_prefix _ _ _
    _ = ∑' u, ((if u.foldl next (.M, 0) = (.M, k) then h.toENNReal.prefixFrom (.M, 0) u
            else 0) * h.toENNReal.trans k .M .I +
          (if u.foldl next (.M, 0) = (.D, k) then h.toENNReal.prefixFrom (.M, 0) u else 0) *
            h.toENNReal.trans k .D .I) *
          (h.toENNReal.trans k .I .I ^ n * (1 - h.toENNReal.trans k .I .I)) := by
        refine tsum_congr fun u => ?_
        have hrw : ∀ v, entryWith k (.M, 0) φ u v * (h.toENNReal.prefixFrom (.M, 0) u *
            h.toENNReal.walkFrom (u.foldl next (.M, 0)) v) =
            (if u.foldl next (.M, 0) = (.M, k) ∨ u.foldl next (.M, 0) = (.D, k) then
              h.toENNReal.prefixFrom (.M, 0) u else 0) *
                (φ v * h.toENNReal.walkFrom (u.foldl next (.M, 0)) v) := by
          intro v; simp only [entryWith]; split_ifs <;> ring
        rw [tsum_congr hrw, ENNReal.tsum_mul_left]
        by_cases hM : u.foldl next (.M, 0) = (.M, k)
        · rw [hM, tsum_runLen _ _ (by omega) n, hexit]
          simp; ring
        · by_cases hD : u.foldl next (.M, 0) = (.D, k)
          · rw [hD, tsum_runLen _ _ (by omega) n, hexit]
            simp; ring
          · simp [hM, hD]
    _ = _ := by
        rw [ENNReal.tsum_mul_right, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
        rfl

private theorem tsum_letters_I_eq_succ {k : ℕ} (hk0 : 0 < k) (hkL : k < L) (n : ℕ) :
    ∑' w, (if letters .I k w = n + 1 then h.walkProb w else 0) =
      h.hit .I k * (1 - h.trans k .I .I) * h.trans k .I .I ^ n := by
  calc ∑' w, (if letters .I k w = n + 1 then h.walkProb w else 0)
      = ∑' w, ((if (visitsFrom (.M, 0) w).count (.I, k) = n + 1 then (1 : ℝ≥0∞) else 0)).toReal *
          h.walkProb w := tsum_congr fun w => by
        simp only [letters, reduceCtorEq, ↓reduceIte]; split_ifs <;> simp
    _ = (∑' w, (if (visitsFrom (.M, 0) w).count (.I, k) = n + 1 then (1 : ℝ≥0∞) else 0) *
          h.toENNReal.walkFrom (.M, 0) w).toReal :=
        tsum_mul_walkProb hs _ (fun w => by split_ifs <;> simp)
    _ = (∑' w, (if (visitsFrom (.M, 0) w).count (.I, k) = n + 1 then
          h.toENNReal.walkFrom (.M, 0) w else 0)).toReal := by
        congr 1; exact tsum_congr fun w => by split_ifs <;> simp
    _ = _ := by
        rw [tsum_count_I_eq_succ hs hk0 hkL n, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ← hit_I_eq hs hk0 hkL, ENNReal.toReal_pow,
          ENNReal.toReal_sub_of_le (toENNReal_self_lt_one hs hk0 hkL).le ENNReal.one_ne_top,
          ENNReal.toReal_one, toReal_trans hs _ hkL (by omega)]
        ring

end Stochastic

/-! ### The forward pass -/

-- `passFrom h n i m`: the triples `(h(M j), h(D j), h(I j))` for `j = i, …, i + n - 1`,
-- computed from `m = h(M i)` with eleven arithmetic operations per node.
noncomputable def passFrom (h : ProfileHMM L α ℝ) : ℕ → ℕ → ℝ → TimeM ℕ (List (ℝ × ℝ × ℝ))
  | 0, _, _ => pure []
  | n + 1, i, m => do
    TimeM.tick 11
    let d := 1 - m
    let ι := m * h.trans i .M .I + d * h.trans i .D .I
    let rest ← h.passFrom n (i + 1)
      (m * h.trans i .M .M + d * h.trans i .D .M + ι * (h.trans i .I .M / (1 - h.trans i .I .I)))
    pure ((m, d, ι) :: rest)

/-- **Forward pass for the hitting probabilities of a profile HMM.** Starting from
`m = A(B, M 1) = trans 0 M M` at node `1`, it lists for each node `i = 1, …, L` the triple
`(m, d, ι)` with `d = 1 - m` and `ι = m A(M i, I i) + d A(D i, I i)`, and passes
`m A(M i, M (i + 1)) + d A(D i, M (i + 1)) + ι A(I i, M (i + 1)) / (1 - A(I i, I i))` on to node
`i + 1`, where division follows the convention `x / 0 = 0`. It charges one unit of time for each
of the eleven arithmetic operations it makes at a node.

Source: Schuster-Böckler, Schultz and Rahmann (2004), Proposition 1: the forward-type dynamic
programming that computes the hitting probabilities. The cost model is not in the source. -/
noncomputable def hitPass (h : ProfileHMM L α ℝ) : TimeM ℕ (List (ℝ × ℝ × ℝ)) :=
  h.passFrom L 1 (h.trans 0 .M .M)

private theorem passFrom_time (h : ProfileHMM L α ℝ) (n i : ℕ) (m : ℝ) :
    (h.passFrom n i m).time = 11 * n := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih => simp [passFrom, ih]; ring

section Stochastic

variable {h : ProfileHMM L α ℝ} (hs : h.IsStochastic)
include hs

private theorem hit_eq_zero_of_not_isState {s : ProfileState} {i : ℕ} (hp : ¬ IsState L (s, i)) :
    h.hit s i = 0 := by
  rw [hit_eq_tsum hs]
  have : ∀ w, (if (s, i) ∈ visitsFrom (.M, 0) w then h.toENNReal.walkFrom (.M, 0) w else 0) =
      0 := by
    intro w
    split_ifs with hm
    · by_contra h0
      exact hp (isState_of_mem_visitsFrom hs isState_begin h0 _ hm)
    · rfl
  simp [this]

private theorem passFrom_ret (n : ℕ) : ∀ i, 1 ≤ i → i + n ≤ L + 1 →
    (h.passFrom n i (h.hit .M i)).ret =
      (List.range' i n).map fun j => (h.hit .M j, h.hit .D j, h.hit .I j) := by
  induction n with
  | zero => intro i _ _; rfl
  | succ n ih =>
    intro i hi hn
    have hD : 1 - h.hit .M i = h.hit .D i := by
      linarith [hit_M_add_hit_D hs hi (show i ≤ L by omega)]
    have hI : h.hit .M i * h.trans i .M .I + h.hit .D i * h.trans i .D .I = h.hit .I i := by
      rcases lt_or_eq_of_le (show i ≤ L by omega) with hiL | hiL
      · exact (hit_I_eq_add hs (by omega) hiL).symm
      · subst hiL
        rw [hit_eq_zero_of_not_isState hs (s := .I) (i := i)
            (fun hp => by have := (hp.2.2 rfl).2; omega),
          hs.no_I_last, hs.no_I_last]
        ring
    simp only [passFrom, TimeM.ret_bind, TimeM.ret_pure, List.range'_succ, List.map_cons, hD, hI]
    congr 1
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rfl
    · rw [← hit_M_succ hs (by omega) (by omega)]
      exact ih (i + 1) (by omega) (by omega)

private theorem hitPass_ret :
    h.hitPass.ret = (List.range' 1 L).map fun i => (h.hit .M i, h.hit .D i, h.hit .I i) := by
  rcases Nat.eq_zero_or_pos L with hL | hL
  · simp [hitPass, passFrom, hL]
  · rw [hitPass, ← hit_M_one hs hL]
    exact passFrom_ret hs L 1 le_rfl (by omega)

end Stochastic

/-! ### HMM logos -/

-- A stack of an HMM logo: its width, the width of its darker part, its height and the
-- heights of its letters.
structure LogoStack (α : Type*) where
  width : ℝ
  hitWidth : ℝ
  height : ℝ
  letterHeight : α → ℝ

open Cslib.Bioinformatics.Motifs.PWM in
-- The stack of the state of type `s` at node `i` in the HMM logo for the background `π`.
noncomputable def logoStack [Fintype α] (h : ProfileHMM L α ℝ) (π : α → ℝ) (s : ProfileState)
    (i : ℕ) : LogoStack α :=
  let e := if s = .I then h.emitI i else h.emitM i
  { width := h.contrib s i
    hitWidth := h.hit s i
    height := infoContent e π
    letterHeight := fun a => e a * infoContent e π }

/-- **HMM logo of a profile HMM.** For a background `π`, the stacks of the emitting states
`M 1, I 1, M 2, …, I (L - 1), M L`. The stack of the state `s` with emission weights `e` has width
its expected contribution `contrib`, of which a first part of width its hitting probability `hit`
is shaded darker, height the information content `infoContent e π` of `e` against `π`, and letters
of heights `e a · infoContent e π`.

Source: Schuster-Böckler, Schultz and Rahmann (2004), HMM Logo layout. -/
noncomputable def logo [Fintype α] (h : ProfileHMM L α ℝ) (π : α → ℝ) : List (LogoStack α) :=
  (List.range' 1 L).flatMap fun i =>
    h.logoStack π .M i :: if i < L then [h.logoStack π .I i] else []

private theorem sum_map_range' (f : ℕ → ℝ) (a n : ℕ) :
    ((List.range' a n).map f).sum = ∑ i ∈ Finset.Ico a (a + n), f i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih, show a + (n + 1) = a + 1 + n by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show a < a + 1 + n by omega)]

private theorem sum_flatMap_range' (g : ℕ → List ℝ) (a n : ℕ) :
    ((List.range' a n).flatMap g).sum = ∑ i ∈ Finset.Ico a (a + n), (g i).sum := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.sum_append, ih,
      show a + (n + 1) = a + 1 + n by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show a < a + 1 + n by omega)]

section Stochastic

variable {h : ProfileHMM L α ℝ} (hs : h.IsStochastic)
include hs

private theorem sum_width_logo [Fintype α] (π : α → ℝ) :
    ((h.logo π).map LogoStack.width).sum = h.expectedLength := by
  rw [expectedLength_eq_sum hs, logo, List.map_flatMap, sum_flatMap_range']
  have hterm : ∀ i, ((h.logoStack π .M i :: if i < L then [h.logoStack π .I i] else []).map
      LogoStack.width).sum = h.contrib .M i + if i < L then h.contrib .I i else 0 := by
    intro i; split_ifs <;> simp [logoStack]
  simp only [hterm]
  rw [show 1 + L = L + 1 by omega, Finset.Ico_add_one_right_eq_Icc, Finset.sum_add_distrib,
    ← Finset.sum_filter]
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

end Stochastic

/-! ### Every walk passes through one of `M i`, `D i` -/

private theorem foldl_next_snd_of_walkFrom_ne_zero [Semiring R] (h : ProfileHMM L α R)
    {q : ProfileState × ℕ} {w : List ProfileState} (hw : h.walkFrom q w ≠ 0) :
    (w.foldl next q).2 = L := by
  induction w generalizing q with
  | nil =>
    simp only [walkFrom] at hw
    by_contra hq
    exact hw (by simp only [List.foldl_nil] at hq; simp [hq])
  | cons t w ih => exact ih (right_ne_zero_of_mul hw)

private theorem exists_mem_visitsFrom {q : ProfileState × ℕ} {w : List ProfileState} {i : ℕ}
    (hq : q.2 < i) (hi : i ≤ (w.foldl next q).2) : ∃ s, s ≠ .I ∧ (s, i) ∈ visitsFrom q w := by
  induction w generalizing q with
  | nil => simp at hi; omega
  | cons t w ih =>
    simp only [List.foldl_cons] at hi
    simp only [visitsFrom, List.mem_cons]
    by_cases ht : t = .I
    · obtain ⟨s, hs, hm⟩ := ih (show (next q t).2 < i by simp [next, ht]; omega) hi
      exact ⟨s, hs, Or.inr hm⟩
    · by_cases hqi : q.2 + 1 = i
      · exact ⟨t, ht, Or.inl (by simp [next, ht, hqi])⟩
      · obtain ⟨s, hs, hm⟩ := ih (show (next q t).2 < i by simp [next, ht]; omega) hi
        exact ⟨s, hs, Or.inr hm⟩

private theorem eq_of_mem_visitsFrom {q : ProfileState × ℕ} {w : List ProfileState} {i : ℕ}
    {s s' : ProfileState} (hs : s ≠ .I) (hs' : s' ≠ .I) (hm : (s, i) ∈ visitsFrom q w)
    (hm' : (s', i) ∈ visitsFrom q w) : s = s' := by
  induction w generalizing q with
  | nil => simp [visitsFrom] at hm
  | cons t w ih =>
    simp only [visitsFrom, List.mem_cons] at hm hm'
    rcases hm with hm | hm <;> rcases hm' with hm' | hm'
    · exact (Prod.mk.inj (hm.trans hm'.symm)).1
    · rw [← hm] at hm'
      exact absurd (lt_of_mem_visitsFrom hm' hs') (lt_irrefl _)
    · rw [← hm'] at hm
      exact absurd (lt_of_mem_visitsFrom hm hs) (lt_irrefl _)
    · exact ih hm hm'

private theorem mem_M_iff_not_mem_D [Semiring R] (h : ProfileHMM L α R) {w : List ProfileState}
    (hw : h.walkFrom (.M, 0) w ≠ 0) {i : ℕ} (hi : 1 ≤ i) (hiL : i ≤ L) :
    (.M, i) ∈ visitsFrom (.M, 0) w ↔ (.D, i) ∉ visitsFrom (.M, 0) w := by
  constructor
  · intro hM hD
    exact absurd (eq_of_mem_visitsFrom (by decide) (by decide) hM hD) (by decide)
  · intro hD
    obtain ⟨s, hs, hm⟩ := exists_mem_visitsFrom (q := (.M, 0)) (w := w) (i := i)
      (show 0 < i by omega) (by rw [foldl_next_snd_of_walkFrom_ne_zero h hw]; exact hiL)
    cases s with
    | M => exact hm
    | I => exact absurd rfl hs
    | D => exact absurd hm hD

private theorem IsPlan7.trans_I_M_div {h : ProfileHMM L α ℝ} (hp : h.IsPlan7) (hs : h.IsStochastic)
    {k : ℕ} (hk0 : 0 < k) (hkL : k < L) : h.trans k .I .M / (1 - h.trans k .I .I) = 1 := by
  have hrow := hs.sum_eq_one k hkL .I (by omega)
  rw [hp.no_ID k] at hrow
  rw [div_eq_one_iff_eq (by linarith [hs.self_lt_one k hk0 hkL])]
  linarith

/-! ### The statement -/

/-- **Hitting probabilities and expected contributions in profile HMMs.** Let `h` have
transition probabilities (`IsStochastic`): insert states at nodes `1, …, L - 1`, the transitions of
Plan 7 or, with `D i → I i` and `I i → D (i + 1)` also allowed, of the SAM-type architecture, and
self-loops of probability less than `1`. Write `h(s i)` for `hit s i`, `c(s i)` for `contrib s i`,
`A` for the transition probabilities and `B` for the begin state. Then:

* the weights `walkProb` of the walks are nonnegative and sum to `1`, so they are the law of a
  random walk, under which `hit s i` is the probability of visiting the state, `contrib s i` the
  expected number of letters it emits and `expectedLength` the expected number of letters;
* a walk of positive probability visits exactly one of `M i`, `D i` for each `1 ≤ i ≤ L`, and
  `h(D i) = 1 - h(M i)`;
* `h(M 1) = A(B, M 1)` when `L ≥ 1`;
* for `1 ≤ i < L`, `h(I i) = h(M i) A(M i, I i) + h(D i) A(D i, I i)` and
  `h(M (i + 1)) = h(M i) A(M i, M (i + 1)) + h(D i) A(D i, M (i + 1)) + h(I i) μ`, where
  `μ = A(I i, M (i + 1)) / (1 - A(I i, I i))` is the source's `μ (i + 1)`;
* for Plan 7 (`IsPlan7`), `h(I i) = h(M i) A(M i, I i)` and
  `h(M (i + 1)) = h(M i) A(M i, M (i + 1)) + h(D i) A(D i, M (i + 1)) + h(I i)` for `1 ≤ i < L`;
* the forward pass `hitPass` returns the triples `(h(M i), h(D i), h(I i))` for `i = 1, …, L` and
  takes time `11 L`;
* `c(M i) = h(M i)` for `1 ≤ i ≤ L`; for `1 ≤ i < L`, a walk visiting `I i` emits there a
  geometric number of letters with exit probability `1 - A(I i, I i)`: the probability that the
  contribution `letters I i` of `I i` is `n + 1` is `h(I i) (1 - A(I i, I i)) A(I i, I i) ^ n`; and
  `c(I i) = h(I i) / (1 - A(I i, I i)) ≥ h(I i)`;
* the expected length `expectedLength` of the emitted sequence is
  `∑_{i = 1}^{L} h(M i) + ∑_{i = 1}^{L - 1} h(I i) / (1 - A(I i, I i))`;
* the widths of the stacks of the HMM logo `logo π` sum to the expected length, and the part of
  each stack shaded for the hitting probability is no wider than the stack.

Source: Schuster-Böckler, Schultz and Rahmann (2004), Propositions 1–3 and the HMM Logo
layout. The count of arithmetic operations of the forward pass is not in the source. -/
theorem hit_contrib [Fintype α] (h : ProfileHMM L α ℝ) (hs : h.IsStochastic) (π : α → ℝ) :
    (HasSum h.walkProb 1 ∧ ∀ w, 0 ≤ h.walkProb w) ∧
    (∀ w, h.walkProb w ≠ 0 → ∀ i, 1 ≤ i → i ≤ L →
      ((.M, i) ∈ visitsFrom (.M, 0) w ↔ (.D, i) ∉ visitsFrom (.M, 0) w)) ∧
    (∀ i, 1 ≤ i → i ≤ L → h.hit .D i = 1 - h.hit .M i) ∧
    (0 < L → h.hit .M 1 = h.trans 0 .M .M) ∧
    (∀ i, 1 ≤ i → i < L →
      h.hit .I i = h.hit .M i * h.trans i .M .I + h.hit .D i * h.trans i .D .I ∧
      h.hit .M (i + 1) = h.hit .M i * h.trans i .M .M + h.hit .D i * h.trans i .D .M +
        h.hit .I i * (h.trans i .I .M / (1 - h.trans i .I .I))) ∧
    (h.IsPlan7 → ∀ i, 1 ≤ i → i < L →
      h.hit .I i = h.hit .M i * h.trans i .M .I ∧
      h.hit .M (i + 1) = h.hit .M i * h.trans i .M .M + h.hit .D i * h.trans i .D .M +
        h.hit .I i) ∧
    (h.hitPass.ret = (List.range' 1 L).map (fun i => (h.hit .M i, h.hit .D i, h.hit .I i)) ∧
      h.hitPass.time = 11 * L) ∧
    (∀ i, 1 ≤ i → i ≤ L → h.contrib .M i = h.hit .M i) ∧
    (∀ i, 1 ≤ i → i < L →
      (∀ n, ∑' w, (if letters .I i w = n + 1 then h.walkProb w else 0) =
        h.hit .I i * (1 - h.trans i .I .I) * h.trans i .I .I ^ n) ∧
      h.contrib .I i = h.hit .I i / (1 - h.trans i .I .I) ∧ h.hit .I i ≤ h.contrib .I i) ∧
    h.expectedLength = ∑ i ∈ Finset.Icc 1 L, h.hit .M i +
      ∑ i ∈ Finset.Icc 1 (L - 1), h.hit .I i / (1 - h.trans i .I .I) ∧
    ((h.logo π).map LogoStack.width).sum = h.expectedLength ∧
    ∀ st ∈ h.logo π, st.hitWidth ≤ st.width := by
  have hI : ∀ i, 1 ≤ i → i < L →
      h.hit .I i = h.hit .M i * h.trans i .M .I + h.hit .D i * h.trans i .D .I ∧
      h.hit .M (i + 1) = h.hit .M i * h.trans i .M .M + h.hit .D i * h.trans i .D .M +
        h.hit .I i * (h.trans i .I .M / (1 - h.trans i .I .I)) :=
    fun i hi hiL => ⟨hit_I_eq_add hs hi hiL, hit_M_succ hs hi hiL⟩
  refine ⟨⟨hasSum_walkProb hs, fun w => (walkFrom_toENNReal hs isState_begin w).1⟩,
    fun w hw i hi hiL => mem_M_iff_not_mem_D h hw hi hiL,
    fun i hi hiL => by linarith [hit_M_add_hit_D hs hi hiL], hit_M_one hs, hI,
    fun hp i hi hiL => ?_, ⟨hitPass_ret hs, passFrom_time h L 1 _⟩,
    fun i hi hiL => contrib_M_eq hs hi hiL,
    fun i hi hiL => ⟨tsum_letters_I_eq_succ hs hi hiL, contrib_I_eq hs hi hiL,
      hit_le_contrib_I hs hi hiL⟩, ?_,
    sum_width_logo hs π, ?_⟩
  · obtain ⟨h1, h2⟩ := hI i hi hiL
    refine ⟨by rw [h1, hp.no_DI, mul_zero, add_zero], ?_⟩
    rw [h2, hp.trans_I_M_div hs hi hiL, mul_one]
  · rw [expectedLength_eq_sum hs]
    congr 1
    · exact Finset.sum_congr rfl fun i hi => by
        simp only [Finset.mem_Icc] at hi; exact contrib_M_eq hs hi.1 hi.2
    · exact Finset.sum_congr rfl fun i hi => by
        simp only [Finset.mem_Icc] at hi; exact contrib_I_eq hs (by omega) (by omega)
  · intro st hst
    simp only [logo, List.mem_flatMap, List.mem_range'_1, List.mem_cons] at hst
    obtain ⟨i, ⟨hi1, hiL⟩, hst⟩ := hst
    rcases hst with rfl | hst
    · simp only [logoStack]
      rw [contrib_M_eq hs hi1 (by omega)]
    · split_ifs at hst with hlt
      · simp only [List.mem_singleton] at hst
        subst hst
        exact hit_le_contrib_I hs hi1 hlt
      · simp at hst

end ProfileHMM

end Cslib.Bioinformatics.HMM
