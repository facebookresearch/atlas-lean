/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Regret
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# TreeSwap and the path mixture lemma

TreeSwap, the reduction of Dagan, Daskalakis, Fishelson and Golowich from swap regret to external
regret, runs instances of an external-regret learner `A` on the nodes of an `M`-ary tree of depth
`d`, one round per leaf: at zero-based round `t`, with base-`M` digits `σ₁, …, σ_d` of `t`, the
instance at level `k + 1` is the one of the node `σ₁ … σ_k`, restarted every `M ^ (d - k)` rounds
and advanced every `M ^ (d - k - 1)` rounds on the average loss of the block of rounds just
completed, and the learner plays the uniform mixture of the `d` recommendations along the
root-to-leaf path. The path mixture lemma bounds its swap regret by the external regret of the
instances: if `A`'s external regret over `M` rounds is at most `ε M`, then TreeSwap's swap regret
over `T` rounds, `M ^ (d - 1) ≤ T ≤ M ^ d`, is at most `T (ε + 3 / d)`.

## Main definitions and statements

* `treeSwap`: the construction, for a learner given by its recommendation as a function of its
  seed and its loss history, with a bank of seeds for the restarted instances.
* `treeSwap_swapRegret_le`: the path mixture lemma, for every seed bank and every sequence of
  losses in the class, and so against every adaptive adversary.
* `treeSwap_hasExpectedSwapRegret`: its expected form, `HasExpectedSwapRegret`, against every
  measurable adaptive adversary and for every law of the seed bank.

## Implementation notes

The learner of `treeSwap` is `treeSwapLearner`, which is defined for every learner `A`; the
bound holds for it without the measurability and expected-regret hypotheses of `treeSwap`
(`treeSwapLearner_swapRegret_le`). The bound is pathwise, as in the source: its hypothesis is a
bound on `A`'s external regret for every seed and every sequence of `M` losses in the class, and
its conclusion holds for every seed bank and every sequence of `T` losses in the class. As the
learner is deterministic once its seeds are fixed, a loss sequence that an adaptive adversary
chooses after seeing the play is one of these sequences. The expected form follows from the bound
for every run of the interaction with a measurable adaptive adversary, whose rounds are measurable
in the two seeds (`regretInteraction_measurable`), so that the swap regret is integrable.

The proof is the source's. Extend the losses by zero beyond `T`, to the `M ^ d` leaves of the
tree, and fix the best swap `φ`. The play of level `k` is constant on each block of
`M ^ (d - k - 1)` rounds, so its loss after `φ` on a block is at least the loss of the best fixed
action on the block, which is the window of a node of level `k + 1`; the loss of level `k + 1` on
that window exceeds it by the external regret of the node's instance, at most `ε` per round when
the window lies within the first `T` rounds and at most the window's length otherwise, for the one
window at each level that `T` cuts. Summing over the levels, the loss of the root level is at most
`T`, the swapped loss of the deepest level is nonnegative, and the cut windows add at most
`2 M ^ (d - 1) ≤ 2 T`.

## References

* Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0: an
  efficient reduction for large action spaces*, Proceedings of the 56th Annual ACM Symposium on
  Theory of Computing (STOC 2024) 1216–1222, Theorem 1.1 and Algorithm 1, open access under
  CC BY 4.0; the full version, arXiv:2310.19786v4 (the version read for the proof), Section 3,
  Assumption 1, Algorithm 1 and Theorem 3.1 with its proof.
* See also B. Peng and A. Rubinstein, *Fast swap regret minimization and applications to
  approximate correlated equilibria*, STOC 2024, arXiv:2310.19647.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Regret

open scoped BigOperators
open MeasureTheory

/-- Level `k.val + 1` advances after a block of this many rounds.
It equals `M ^ (d - (k.val + 1))`. -/
def treeSwapBlockSize (M d : ℕ) (k : Fin d) : ℕ :=
  M ^ (d - (k.val + 1))

/-- Level `k.val + 1` restarts after this many rounds. It equals `M ^ (d - k.val)`. -/
def treeSwapRestartSize (M d : ℕ) (k : Fin d) : ℕ :=
  M ^ (d - k.val)

/-- The `k.val + 1` digit of the zero-based round index, padded to depth `d`.
The most significant digit comes first; `Nat.getD_digits` gives the quotient formula. -/
def treeSwapDigit (M d t : ℕ) (k : Fin d) : ℕ :=
  (Nat.digits M t).getD (d - (k.val + 1)) 0

/-- Average losses of the completed blocks since the active level's last restart.
The unfinished block is excluded, so no future loss is read. -/
noncomputable def treeSwapFeedback {K : Type*} (M d : ℕ) (k : Fin d)
    (history : List (K → ℝ)) : List (K → ℝ) :=
  let b := treeSwapBlockSize M d k
  let r := treeSwapRestartSize M d k
  let start := history.length / r * r
  List.ofFn fun j : Fin (history.length / b % M) =>
    fun a => (∑ i : Fin b, (history.getD (start + j.val * b + i.val) 0) a) / (b : ℝ)

/-- A causal interaction: the adversary sees the past distributions and losses and
the current distribution. Learner and adversary seeds are separate arguments. -/
noncomputable def regretInteraction {K Ξ Ω : Type*} [Fintype K]
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ)
    (ξ : Ξ) (ω : Ω) : ℕ → List ((K → ℝ) × (K → ℝ))
  | 0 => []
  | n + 1 =>
    let history := regretInteraction A B ξ ω n
    let p : K → ℝ := (A ξ (history.map Prod.snd)).weights
    history ++ [(p, B ω history p)]

/-- A learner's recommendation is measurable in its seed and every finite loss history. -/
def IsMeasurableRegretLearner {K Ξ : Type*} [Fintype K] [MeasurableSpace Ξ]
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) : Prop :=
  ∀ (n : ℕ) (a : K), Measurable fun x : Ξ × (Fin n → K → ℝ) =>
    (A x.1 (List.ofFn x.2)).weights a

/-- An adaptive adversary supplies a loss in the allowed class, measurably in its
seed, the finite history of play and losses, and the current distribution. -/
def IsRegretAdversary {K Ω : Type*} [MeasurableSpace Ω] (F : Set (K → ℝ))
    (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ) : Prop :=
  (∀ ω history p, B ω history p ∈ F) ∧
    ∀ (n : ℕ) (a : K),
      Measurable fun x : Ω × ((Fin n → (K → ℝ) × (K → ℝ)) × (K → ℝ)) =>
        B x.1 (List.ofFn x.2.1) x.2.2 a

/-- Expected cumulative external regret against every adaptive adversary.
It holds exactly when the learner is measurable and, at every horizon `T`, for every measurable
adaptive adversary with losses in `F` and every seed law of the adversary, the external regret
over the first `T` rounds is integrable with expectation at most `R T`.
The product measure makes the two random seeds independent; measurability is
required so the outer expectation has its probabilistic meaning. -/
def HasExpectedExternalRegret {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [MeasurableSpace Ξ] (F : Set (K → ℝ))
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (R : ℕ → ℝ) : Prop :=
  IsMeasurableRegretLearner A ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ) (T : ℕ),
      IsRegretAdversary F B →
      let regret := fun x : Ξ × Ω =>
        let history := regretInteraction A B x.1 x.2 T
        externalRegret (fun t : Fin T => (history.getD t.val (0, 0)).1)
          (fun t : Fin T => (history.getD t.val (0, 0)).2)
      Integrable regret (μ.prod ν) ∧ ∫ x, regret x ∂(μ.prod ν) ≤ R T

/-- Expected normalized distributional swap regret against every adaptive adversary.
It holds exactly when `1 ≤ T`, the learner is measurable and, for every measurable adaptive
adversary with losses in `F` and every seed law of the adversary, the swap regret over the first
`T` rounds divided by `T` is integrable with expectation at most `ε`.
The existing `swapRegret` is cumulative, hence the explicit division by `T`. -/
def HasExpectedSwapRegret {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [MeasurableSpace Ξ] (F : Set (K → ℝ))
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (T : ℕ) (ε : ℝ) : Prop :=
  1 ≤ T ∧ IsMeasurableRegretLearner A ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
      (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ),
      IsRegretAdversary F B →
      let regret := fun x : Ξ × Ω =>
        let history := regretInteraction A B x.1 x.2 T
        swapRegret (fun t : Fin T => (history.getD t.val (0, 0)).1)
          (fun t : Fin T => (history.getD t.val (0, 0)).2) / (T : ℝ)
      Integrable regret (μ.prod ν) ∧ ∫ x, regret x ∂(μ.prod ν) ≤ ε

variable {K Ξ : Type*} [Fintype K]

/-! ### Arithmetic of the tree -/

-- The restart size of a level is `M` times its block size.
theorem treeSwapRestartSize_eq (M d : ℕ) (k : Fin d) :
    treeSwapRestartSize M d k = treeSwapBlockSize M d k * M := by
  have hk := k.isLt
  unfold treeSwapRestartSize treeSwapBlockSize
  rw [← pow_succ]
  congr 1
  omega

theorem treeSwapBlockSize_pos {M : ℕ} (hM : 0 < M) (d : ℕ) (k : Fin d) :
    0 < treeSwapBlockSize M d k :=
  pow_pos hM _

-- `t % M ^ d` is the sum of the first `d` base-`M` digits of `t` times their place values.
private theorem mod_pow_eq_sum_digits (M t : ℕ) : ∀ d : ℕ,
    t % M ^ d = ∑ j ∈ Finset.range d, t / M ^ j % M * M ^ j
  | 0 => by simp [Nat.mod_one]
  | d + 1 => by
    rw [Finset.sum_range_succ, ← mod_pow_eq_sum_digits M t d, pow_succ, Nat.mod_mul]
    ring

-- The rounds before the current one in the current block: a round of a completed block of the
-- node's window comes before round `t`.
private theorem lt_of_lt_digit {t b M j i : ℕ} (hj : j < t / b % M) (hi : i < b) :
    t / (b * M) * (b * M) + j * b + i < t := by
  have h1 := Nat.div_add_mod' t (b * M)
  have h2 : t % (b * M) = t % b + b * (t / b % M) := Nat.mod_mul
  have h3 : (j + 1) * b ≤ t / b % M * b := Nat.mul_le_mul_right _ hj
  nlinarith [Nat.zero_le (t % b)]

-- A round in the block `c` of size `b` has quotient `c`.
private theorem add_div_of_lt {c b i : ℕ} (hi : i < b) : (c * b + i) / b = c :=
  Nat.div_eq_of_lt_le (by omega) (by nlinarith)

-- Regrouping a sum over `N * b` rounds into `N` blocks of `b` rounds.
private theorem sum_range_mul_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (b : ℕ) :
    ∀ N : ℕ, ∑ t ∈ Finset.range (N * b), f t =
      ∑ c ∈ Finset.range N, ∑ i ∈ Finset.range b, f (c * b + i)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, ← sum_range_mul_eq f b N, add_mul, one_mul,
      Finset.sum_range_add]

/-! ### Distributions and averages -/

private theorem sum_weights_eq_one (x : Convexity.StdSimplex ℝ K) : ∑ a, x.weights a = 1 :=
  ((isSimplex_iff _).mp (isSimplex_weights x)).2

omit [Fintype K] in
-- The average of `b ≥ 1` loss vectors of a convex class is in the class.
private theorem avg_mem {F : Set (K → ℝ)} (hF : Convex ℝ F) {b : ℕ} (hb : 0 < b)
    (g : Fin b → K → ℝ) (hg : ∀ i, g i ∈ F) : (fun a => (∑ i, g i a) / (b : ℝ)) ∈ F := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h : (fun a => (∑ i, g i a) / (b : ℝ)) = ∑ i, (1 / (b : ℝ)) • g i := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    field_simp
  rw [h]
  refine hF.sum_mem (fun i _ => by positivity) ?_ (fun i _ => hg i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### The construction -/

-- The learner of TreeSwap: for a seed bank and a loss history, the uniform mixture of the
-- recommendations of the `d` levels, each the recommendation of `A`, with the seed of its current
-- node, on the average losses of the completed blocks since the node's restart.
noncomputable def treeSwapLearner (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (M d : ℕ) (hd : 1 ≤ d) (seed : Fin d → ℕ → Ξ) (history : List (K → ℝ)) :
    Convexity.StdSimplex ℝ K :=
  Convexity.StdSimplex.ofWeights
    (fun a => (∑ k : Fin d, (A (seed k (history.length / treeSwapRestartSize M d k))
      (treeSwapFeedback M d k history)).weights a) / (d : ℝ))
    (fun a => div_nonneg (Finset.sum_nonneg fun k _ => (A _ _).nonneg a) (Nat.cast_nonneg d))
    (by
      have hd' : (d : ℝ) ≠ 0 := by
        have : (0 : ℝ) < d := by exact_mod_cast hd
        exact this.ne'
      rw [← Finset.sum_div, Finset.sum_comm]
      simp only [fun k : Fin d => ((isSimplex_iff _).mp (isSimplex_weights
          (A (seed k (history.length / treeSwapRestartSize M d k))
            (treeSwapFeedback M d k history)))).2,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact div_self hd')

theorem treeSwapLearner_weights (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (M d : ℕ) (hd : 1 ≤ d) (seed : Fin d → ℕ → Ξ) (history : List (K → ℝ)) (a : K) :
    (treeSwapLearner A M d hd seed history).weights a =
      (∑ k : Fin d, (A (seed k (history.length / treeSwapRestartSize M d k))
        (treeSwapFeedback M d k history)).weights a) / (d : ℝ) :=
  Convexity.StdSimplex.ofWeights_weights _ _ _ a


/-! ### The fields of the construction -/

omit [Fintype K] in
-- The digits of a round are below the base.
theorem treeSwapDigit_eq {M : ℕ} (hM : 2 ≤ M) (d t : ℕ) (k : Fin d) :
    treeSwapDigit M d t k = t / treeSwapBlockSize M d k % M := by
  unfold treeSwapDigit treeSwapBlockSize
  rw [Nat.getD_digits _ _ hM]

theorem treeSwapDigit_lt {M : ℕ} (hM : 2 ≤ M) (d t : ℕ) (k : Fin d) :
    treeSwapDigit M d t k < M := by
  rw [treeSwapDigit_eq hM]
  exact Nat.mod_lt _ (by omega)

-- A round below `M ^ d` is the sum of its digits times the block sizes of their levels.
theorem eq_sum_treeSwapDigit {M d t : ℕ} (hM : 2 ≤ M) (ht : t < M ^ d) :
    t = ∑ k : Fin d, treeSwapDigit M d t k * treeSwapBlockSize M d k := by
  have h := mod_pow_eq_sum_digits M t d
  rw [Nat.mod_eq_of_lt ht] at h
  simp_rw [treeSwapDigit_eq hM]
  unfold treeSwapBlockSize
  rw [Fin.sum_univ_eq_sum_range (fun k => t / M ^ (d - (k + 1)) % M * M ^ (d - (k + 1))) d]
  refine h.trans ?_
  rw [← Finset.sum_range_reflect (fun j => t / M ^ j % M * M ^ j) d]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hj' : d - 1 - j = d - (j + 1) := by omega
  rw [hj']

theorem treeSwapFeedback_length {L : Type*} (M d : ℕ) (k : Fin d) (history : List (L → ℝ)) :
    (treeSwapFeedback M d k history).length = history.length / treeSwapBlockSize M d k % M := by
  simp [treeSwapFeedback]

omit [Fintype K] in
-- The feedback of a level consists of averages of losses of the history.
theorem treeSwapFeedback_mem {F : Set (K → ℝ)} (hF : Convex ℝ F) {M : ℕ} (hM : 0 < M)
    (d : ℕ) (k : Fin d) (history : List (K → ℝ)) (hhist : ∀ l ∈ history, l ∈ F) :
    ∀ l ∈ treeSwapFeedback M d k history, l ∈ F := by
  intro l hl
  simp only [treeSwapFeedback, List.mem_ofFn] at hl
  obtain ⟨j, rfl⟩ := hl
  refine avg_mem hF (treeSwapBlockSize_pos hM d k) _ fun i => ?_
  have hidx : history.length / treeSwapRestartSize M d k * treeSwapRestartSize M d k +
      j * treeSwapBlockSize M d k + i < history.length := by
    rw [treeSwapRestartSize_eq]
    exact lt_of_lt_digit j.isLt i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
  exact hhist _ (List.getElem_mem hidx)

-- The learner of TreeSwap is measurable in its seed bank and its history when `A` is.
theorem treeSwapLearner_isMeasurable [MeasurableSpace Ξ]
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) (hA : IsMeasurableRegretLearner A)
    (M d : ℕ) (hd : 1 ≤ d) : IsMeasurableRegretLearner (treeSwapLearner A M d hd) := by
  intro n a
  have key : ∀ k : Fin d, Measurable fun x : (Fin d → ℕ → Ξ) × (Fin n → K → ℝ) =>
      (A (x.1 k (n / treeSwapRestartSize M d k))
        (treeSwapFeedback M d k (List.ofFn x.2))).weights a := by
    intro k
    let g : (Fin n → K → ℝ) → Fin (n / treeSwapBlockSize M d k % M) → K → ℝ := fun v j a' =>
      (∑ i : Fin (treeSwapBlockSize M d k), ((List.ofFn v).getD
        (n / treeSwapRestartSize M d k * treeSwapRestartSize M d k +
          j * treeSwapBlockSize M d k + i) 0) a') / (treeSwapBlockSize M d k : ℝ)
    have hfb : ∀ v : Fin n → K → ℝ,
        treeSwapFeedback M d k (List.ofFn v) = List.ofFn (g v) := by
      intro v
      apply List.ext_getElem
      · simp [treeSwapFeedback, g]
      · intro j h1 h2
        simp [treeSwapFeedback, g]
    have hg : Measurable g := by
      refine Measurable.of_eval fun j => Measurable.of_eval fun a' => ?_
      refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
      by_cases h : n / treeSwapRestartSize M d k * treeSwapRestartSize M d k +
          ↑j * treeSwapBlockSize M d k + ↑i < n
      · have he : (fun v : Fin n → K → ℝ => ((List.ofFn v).getD
            (n / treeSwapRestartSize M d k * treeSwapRestartSize M d k +
              ↑j * treeSwapBlockSize M d k + ↑i) 0) a') = fun v => v ⟨_, h⟩ a' := by
          funext v
          simp [List.getD_eq_getElem?_getD, h]
        rw [he]
        exact (measurable_pi_apply a').comp (measurable_pi_apply _)
      · have he : (fun v : Fin n → K → ℝ => ((List.ofFn v).getD
            (n / treeSwapRestartSize M d k * treeSwapRestartSize M d k +
              ↑j * treeSwapBlockSize M d k + ↑i) 0) a') = fun _ => 0 := by
          funext v
          simp [List.getD_eq_getElem?_getD, h]
        rw [he]
        exact measurable_const
    have hcomp : Measurable fun x : (Fin d → ℕ → Ξ) × (Fin n → K → ℝ) =>
        (x.1 k (n / treeSwapRestartSize M d k), g x.2) :=
      ((measurable_pi_apply _).comp ((measurable_pi_apply k).comp measurable_fst)).prodMk
        (hg.comp measurable_snd)
    have hm : Measurable ((fun y : Ξ × (Fin (n / treeSwapBlockSize M d k % M) → K → ℝ) =>
        (A y.1 (List.ofFn y.2)).weights a) ∘ fun x : (Fin d → ℕ → Ξ) × (Fin n → K → ℝ) =>
          (x.1 k (n / treeSwapRestartSize M d k), g x.2)) := (hA _ a).comp hcomp
    have he : (fun x : (Fin d → ℕ → Ξ) × (Fin n → K → ℝ) =>
        (A (x.1 k (n / treeSwapRestartSize M d k))
          (treeSwapFeedback M d k (List.ofFn x.2))).weights a) =
        ((fun y : Ξ × (Fin (n / treeSwapBlockSize M d k % M) → K → ℝ) =>
          (A y.1 (List.ofFn y.2)).weights a) ∘ fun x : (Fin d → ℕ → Ξ) × (Fin n → K → ℝ) =>
            (x.1 k (n / treeSwapRestartSize M d k), g x.2)) := by
      funext x
      simp only [Function.comp, hfb]
    rw [he]
    exact hm
  have hsum : (fun x : (Fin d → ℕ → Ξ) × (Fin n → K → ℝ) =>
      (treeSwapLearner A M d hd x.1 (List.ofFn x.2)).weights a) = fun x =>
        (∑ k : Fin d, (A (x.1 k (n / treeSwapRestartSize M d k))
          (treeSwapFeedback M d k (List.ofFn x.2))).weights a) / (d : ℝ) := by
    funext x
    rw [treeSwapLearner_weights, List.length_ofFn]
  change Measurable fun x : (Fin d → ℕ → Ξ) × (Fin n → K → ℝ) =>
    (treeSwapLearner A M d hd x.1 (List.ofFn x.2)).weights a
  rw [hsum]
  exact (Finset.measurable_sum _ fun k _ => key k).div_const _

/-- **TreeSwap, distributional construction.** For a finite nonempty action type,
a convex class of `[0,1]` loss vectors, and an external-regret learner `A`, construct
a causal learner on `1 ≤ T ≤ M ^ d` rounds, with `M ≥ 2` and `d ≥ 1`.

At zero-based round `history.length` (round `t - 1` in one-based notation), level
`k.val + 1` uses the seed indexed by the prefix `history.length / M ^ (d - k.val)`.
Its feedback consists exactly of the completed blocks since that node's restart.
The played distribution is the uniform mixture of the `d` current recommendations.

The digit and feedback clauses record the positional indexing and the legality of
the block averages. The seed bank allows independent random seeds for restarted
instances without identifying distributional play with sampled-action play.

Source: Dagan, Daskalakis, Fishelson and Golowich, *From External to Swap Regret 2.0*
(STOC 2024, arXiv:2310.19786), Algorithm 1. Theorem 3.1's regret guarantee applies
only when `M ^ (d - 1) ≤ T ≤ M ^ d`; its quantitative bound is not part of this
construction statement. -/
noncomputable def treeSwap {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [MeasurableSpace Ξ] (F : Set (K → ℝ)) (hF : Convex ℝ F)
    (_hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (R : ℕ → ℝ)
    (hA : HasExpectedExternalRegret F A μ R)
    (M d T : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d) (_hT : 1 ≤ T) (hTmax : T ≤ M ^ d) :
    { P : (Fin d → ℕ → Ξ) → List (K → ℝ) → Convexity.StdSimplex ℝ K //
      IsMeasurableRegretLearner P ∧
      ∀ seed history, (∀ l ∈ history, l ∈ F) → history.length < T →
        (∀ k : Fin d, treeSwapDigit M d history.length k < M) ∧
        history.length = ∑ k : Fin d,
          treeSwapDigit M d history.length k * treeSwapBlockSize M d k ∧
        (∀ k : Fin d, (treeSwapFeedback M d k history).length =
          treeSwapDigit M d history.length k) ∧
        (∀ k : Fin d, ∀ l ∈ treeSwapFeedback M d k history, l ∈ F) ∧
        ∀ a, (P seed history).weights a =
          (∑ k : Fin d,
            (A (seed k (history.length / treeSwapRestartSize M d k))
              (treeSwapFeedback M d k history)).weights a) / (d : ℝ) } :=
  ⟨treeSwapLearner A M d hd, treeSwapLearner_isMeasurable A hA.1 M d hd,
    fun _seed history hhist hlen =>
      ⟨fun k => treeSwapDigit_lt hM d _ k,
        eq_sum_treeSwapDigit hM (lt_of_lt_of_le hlen hTmax),
        fun k => by rw [treeSwapFeedback_length, treeSwapDigit_eq hM],
        fun k => treeSwapFeedback_mem hF (by omega) d k history hhist,
        fun a => treeSwapLearner_weights A M d hd _ history a⟩⟩

/-! ### The analysis -/

-- The loss sequence, extended by zero losses after round `T`.
private noncomputable def extLoss {L : Type*} {T : ℕ} (loss : Fin T → L → ℝ) (t : ℕ) : L → ℝ :=
  if h : t < T then loss ⟨t, h⟩ else 0

-- The average of the `b` losses from round `s` on.
private noncomputable def blockAvg {L : Type*} (ℓ : ℕ → L → ℝ) (b s : ℕ) : L → ℝ :=
  fun a => (∑ i : Fin b, ℓ (s + i) a) / (b : ℝ)

-- The play of level `k` on its block `c`: the recommendation of the instance of the node `c / M`
-- after the averages of the node's first `c % M` blocks.
private noncomputable def levelPlay (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) (M d : ℕ)
    (seed : Fin d → ℕ → Ξ) (ℓ : ℕ → K → ℝ) (k : Fin d) (c : ℕ) : K → ℝ :=
  (A (seed k (c / M)) ((List.ofFn fun j : Fin M => blockAvg ℓ (treeSwapBlockSize M d k)
    (c / M * treeSwapRestartSize M d k + j * treeSwapBlockSize M d k)).take (c % M))).weights

omit [Fintype K] in
-- The feedback of a level, when the history agrees with `ℓ`.
private theorem treeSwapFeedback_eq_take {M : ℕ} (hM : 0 < M) (d : ℕ) (k : Fin d)
    (history : List (K → ℝ)) (ℓ : ℕ → K → ℝ)
    (hℓ : ∀ i < history.length, history.getD i 0 = ℓ i) :
    treeSwapFeedback M d k history =
      (List.ofFn fun j : Fin M => blockAvg ℓ (treeSwapBlockSize M d k)
        (history.length / treeSwapRestartSize M d k * treeSwapRestartSize M d k +
          j * treeSwapBlockSize M d k)).take (history.length / treeSwapBlockSize M d k % M) := by
  apply List.ext_getElem
  · simp [treeSwapFeedback, (Nat.mod_lt _ hM).le]
  · intro j h1 h2
    have hj : j < history.length / treeSwapBlockSize M d k % M := by
      simpa [treeSwapFeedback] using h1
    simp only [treeSwapFeedback, List.getElem_ofFn, List.getElem_take]
    funext a
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hℓ _ ?_]
    rw [treeSwapRestartSize_eq]
    exact lt_of_lt_digit hj i.isLt

-- The play of TreeSwap at round `t < T` is the mixture of the plays of the levels on their
-- blocks of round `t`.
private theorem treeSwapLearner_take {T : ℕ} (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    {M : ℕ} (hM : 0 < M) (d : ℕ) (hd : 1 ≤ d) (seed : Fin d → ℕ → Ξ) (loss : Fin T → K → ℝ)
    {t : ℕ} (ht : t < T) (a : K) :
    (treeSwapLearner A M d hd seed ((List.ofFn loss).take t)).weights a =
      (∑ k : Fin d, levelPlay A M d seed (extLoss loss) k (t / treeSwapBlockSize M d k) a) /
        (d : ℝ) := by
  rw [treeSwapLearner_weights]
  have hlen : ((List.ofFn loss).take t).length = t := by simp [ht.le]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [treeSwapFeedback_eq_take hM d k _ (extLoss loss) ?_, hlen]
  · unfold levelPlay
    rw [Nat.div_div_eq_div_mul, ← treeSwapRestartSize_eq]
  · intro i hi
    rw [hlen] at hi
    simp [extLoss, List.getD_eq_getElem?_getD, hi, lt_trans hi ht]

-- A distribution's average of a vector after a remapping is at least the vector's minimum.
private theorem inf'_le_sum_mul [Nonempty K] {p : K → ℝ} (hp : IsSimplex p) (X : K → ℝ)
    (φ : K → K) : Finset.univ.inf' Finset.univ_nonempty X ≤ ∑ a, p a * X (φ a) := by
  obtain ⟨h0, h1⟩ := (isSimplex_iff p).mp hp
  calc Finset.univ.inf' Finset.univ_nonempty X =
        ∑ a, p a * Finset.univ.inf' Finset.univ_nonempty X := by
          rw [← Finset.sum_mul, h1, one_mul]
    _ ≤ ∑ a, p a * X (φ a) := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ _)) (h0 a)

-- A block sum of the losses as `b'` times the sum of the averages of its `M` sub-blocks.
private theorem sum_block_eq {L : Type*} (ℓ : ℕ → L → ℝ) {M b b' : ℕ} (hb' : 0 < b')
    (hb : b = b' * M) (s : ℕ) (a : L) :
    ∑ i ∈ Finset.range b, ℓ (s + i) a =
      (b' : ℝ) * ∑ j : Fin M, blockAvg ℓ b' (s + j * b') a := by
  have hb'0 : (b' : ℝ) ≠ 0 := by exact_mod_cast hb'.ne'
  rw [hb, Nat.mul_comm b' M, sum_range_mul_eq _ b' M, Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range b', ℓ (s + (j * b' + i)) a) M]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold blockAvg
  rw [Fin.sum_univ_eq_sum_range (fun i => ℓ (s + ↑j * b' + i) a) b', mul_div_cancel₀ _ hb'0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_assoc]


-- Two consecutive levels: the loss of the deeper level minus the swapped loss of the shallower
-- one is at most `ε T` plus a block of the shallower level. The shallower level plays `G0 c` on
-- its block `c` of `b` rounds; the deeper level plays `G1 c` on its block `c` of `b'` rounds,
-- and on the node `c` of `M` such blocks it plays the run of `A` with seed `ξ c` on their
-- averages.
private theorem pair_bound [Nonempty K] {F : Set (K → ℝ)} (hF : Convex ℝ F)
    (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) {M b b' N0 T : ℕ} (hM : 0 < M)
    (hb' : 0 < b') (hb : b = b' * M) (hT : T ≤ N0 * b) {ε : ℝ} (hε : 0 ≤ ε)
    (hreg : ∀ (ξ : Ξ) (ls : Fin M → K → ℝ), (∀ j, ls j ∈ F) →
      externalRegret (fun j : Fin M => (A ξ ((List.ofFn ls).take j)).weights) ls ≤ ε * M)
    (ℓ : ℕ → K → ℝ) (hℓF : ∀ t < T, ℓ t ∈ F) (hℓ0 : ∀ t, T ≤ t → ℓ t = 0)
    (G0 G1 : ℕ → K → ℝ) (hG0 : ∀ c, IsSimplex (G0 c)) (hG1 : ∀ c, IsSimplex (G1 c))
    (ξ : ℕ → Ξ)
    (hnode : ∀ c j, j < M → G1 (c * M + j) =
      ⇑(A (ξ c) ((List.ofFn fun j : Fin M => blockAvg ℓ b' (c * b + j * b')).take j)).weights)
    (φ : K → K) :
    ∑ t ∈ Finset.range (N0 * b), ∑ a, G1 (t / b') a * ℓ t a -
      ∑ t ∈ Finset.range (N0 * b), ∑ a, G0 (t / b) a * ℓ t (φ a) ≤ ε * T + b := by
  have hb0 : 0 < b := by rw [hb]; positivity
  have hℓ01 : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1 := by
    intro t a
    by_cases ht : t < T
    · exact hLoss _ (hℓF t ht) a
    · rw [hℓ0 t (not_lt.mp ht)]
      simp
  have hin1 : ∀ p : K → ℝ, IsSimplex p → ∀ t, ∑ a, p a * ℓ t a ≤ 1 := by
    intro p hp t
    obtain ⟨h0, h1⟩ := (isSimplex_iff p).mp hp
    calc ∑ a, p a * ℓ t a ≤ ∑ a, p a * 1 :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hℓ01 t a).2 (h0 a)
      _ = 1 := by simp [h1]
  -- The nodes of the deeper level and their best fixed actions.
  let B : ℕ → ℝ := fun c =>
    Finset.univ.inf' Finset.univ_nonempty fun a => ∑ i ∈ Finset.range b, ℓ (c * b + i) a
  let An : ℕ → ℝ := fun c =>
    ∑ i ∈ Finset.range b, ∑ a, G1 ((c * b + i) / b') a * ℓ (c * b + i) a
  let Sn : ℕ → ℝ := fun c =>
    ∑ i ∈ Finset.range b, ∑ a, G0 ((c * b + i) / b) a * ℓ (c * b + i) (φ a)
  have hB0 : ∀ c, 0 ≤ B c := fun c =>
    Finset.le_inf' _ _ fun a _ => Finset.sum_nonneg fun i _ => (hℓ01 _ _).1
  -- The swapped loss of the shallower level on a block is at least its best fixed action.
  have hS : ∀ c, B c ≤ Sn c := by
    intro c
    have hc : ∀ i ∈ Finset.range b, (c * b + i) / b = c :=
      fun i hi => add_div_of_lt (Finset.mem_range.mp hi)
    have : Sn c = ∑ a, G0 c a * ∑ i ∈ Finset.range b, ℓ (c * b + i) (φ a) := by
      have e1 : Sn c = ∑ i ∈ Finset.range b, ∑ a, G0 c a * ℓ (c * b + i) (φ a) :=
        Finset.sum_congr rfl fun i hi => by rw [hc i hi]
      rw [e1, Finset.sum_comm]
      simp only [Finset.mul_sum]
    rw [this]
    exact inf'_le_sum_mul (hG0 c) _ φ
  -- The loss of a node of the deeper level is at most its window's length.
  have hAn : ∀ c, An c ≤ b := by
    intro c
    calc An c ≤ ∑ i ∈ Finset.range b, (1 : ℝ) := Finset.sum_le_sum fun i _ => hin1 _ (hG1 _) _
      _ = b := by simp
  -- A node whose window lies after round `T` has no loss.
  have hAn0 : ∀ c, T ≤ c * b → An c = 0 := by
    intro c hc
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ => ?_
    rw [hℓ0 _ (by omega)]
    simp
  -- A node whose window lies within the first `T` rounds has at most `ε b` regret.
  have hcomplete : ∀ c, (c + 1) * b ≤ T → An c - B c ≤ ε * b := by
    intro c hc
    let ls : Fin M → K → ℝ := fun j => blockAvg ℓ b' (c * b + j * b')
    have hlsF : ∀ j, ls j ∈ F := by
      intro j
      refine avg_mem hF hb' _ fun i => hℓF _ ?_
      have hj := j.isLt
      have hi := i.isLt
      have h1 : (j : ℕ) * b' + i < b := by
        rw [hb]
        nlinarith
      nlinarith
    let P : ℕ → K → ℝ := fun j => ⇑(A (ξ c) ((List.ofFn ls).take j)).weights
    have hsum : ∀ a, ∑ i ∈ Finset.range b, ℓ (c * b + i) a =
        (b' : ℝ) * cumulativeLoss ls a := by
      intro a
      rw [sum_block_eq ℓ hb' hb (c * b) a]
      rfl
    have hAeq : An c = (b' : ℝ) * expectedLoss (fun j : Fin M => P j) ls := by
      have hsplit : ∀ g : ℕ → ℝ, ∑ i ∈ Finset.range b, g i =
          ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range b', g (j * b' + i) := by
        intro g
        rw [show b = M * b' by rw [hb, Nat.mul_comm]]
        exact sum_range_mul_eq g b' M
      let f : ℕ → ℝ := fun i => ∑ a, G1 ((c * b + i) / b') a * ℓ (c * b + i) a
      calc An c = ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range b', f (j * b' + i) := hsplit f
        _ = ∑ j : Fin M, ∑ i ∈ Finset.range b', f (↑j * b' + i) :=
            (Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range b', f (j * b' + i)) M).symm
        _ = ∑ j : Fin M, (b' : ℝ) * ∑ a, P j a * ls j a := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hj := j.isLt
            have hidx : ∀ i ∈ Finset.range b', (c * b + (↑j * b' + i)) / b' = c * M + ↑j := by
              intro i hi
              have : c * b + (↑j * b' + i) = (c * M + ↑j) * b' + i := by
                rw [hb]
                ring
              rw [this, add_div_of_lt (Finset.mem_range.mp hi)]
            have e1 : ∑ i ∈ Finset.range b', f (↑j * b' + i) =
                ∑ i ∈ Finset.range b', ∑ a, P j a * ℓ (c * b + (↑j * b' + i)) a :=
              Finset.sum_congr rfl fun i hi => by
                simp only [f, P]
                rw [hidx i hi, hnode c j hj]
            have hbl : ∀ a, ∑ i ∈ Finset.range b', ℓ (c * b + (↑j * b' + i)) a =
                (b' : ℝ) * ls j a := by
              intro a
              have hb'0 : (b' : ℝ) ≠ 0 := by exact_mod_cast hb'.ne'
              simp only [ls, blockAvg]
              rw [Fin.sum_univ_eq_sum_range (fun i => ℓ (c * b + ↑j * b' + i) a) b',
                mul_div_cancel₀ _ hb'0]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [add_assoc]
            rw [e1, Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.mul_sum, hbl a]
            ring
        _ = (b' : ℝ) * expectedLoss (fun j : Fin M => P j) ls := by
            rw [expectedLoss, Finset.mul_sum]
    have hBc : (b' : ℝ) * Finset.univ.inf' Finset.univ_nonempty (cumulativeLoss ls) ≤ B c := by
      refine Finset.le_inf' _ _ fun a _ => ?_
      rw [hsum a]
      exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ a)) (Nat.cast_nonneg _)
    have hR := hreg (ξ c) ls hlsF
    have hb'0 : (0 : ℝ) ≤ b' := Nat.cast_nonneg _
    calc An c - B c ≤ (b' : ℝ) * (expectedLoss (fun j : Fin M => P j) ls -
          Finset.univ.inf' Finset.univ_nonempty (cumulativeLoss ls)) := by
          rw [hAeq]
          linarith
      _ ≤ (b' : ℝ) * (ε * M) := mul_le_mul_of_nonneg_left hR hb'0
      _ = ε * b := by
          rw [hb]
          push_cast
          ring
  -- Regroup the rounds into the nodes.
  have hq : T / b ≤ N0 := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hT)
  have hsplit : ∑ t ∈ Finset.range (N0 * b), ∑ a, G1 (t / b') a * ℓ t a -
      ∑ t ∈ Finset.range (N0 * b), ∑ a, G0 (t / b) a * ℓ t (φ a) =
      ∑ c ∈ Finset.range N0, (An c - Sn c) := by
    rw [sum_range_mul_eq _ b N0, sum_range_mul_eq _ b N0, ← Finset.sum_sub_distrib]
  rw [hsplit, ← Finset.sum_range_add_sum_Ico _ hq]
  have h1 : ∑ c ∈ Finset.range (T / b), (An c - Sn c) ≤ ε * T := by
    calc ∑ c ∈ Finset.range (T / b), (An c - Sn c) ≤ ∑ c ∈ Finset.range (T / b), ε * b := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hc' : (c + 1) * b ≤ T := by
            have := Finset.mem_range.mp hc
            calc (c + 1) * b ≤ T / b * b := Nat.mul_le_mul_right _ this
              _ ≤ T := Nat.div_mul_le_self T b
          linarith [hcomplete c hc', hS c]
      _ = ((T / b : ℕ) : ℝ) * (ε * b) := by simp
      _ ≤ ε * T := by
          have : ((T / b : ℕ) : ℝ) * b ≤ T := by exact_mod_cast Nat.div_mul_le_self T b
          nlinarith
  have h2 : ∑ c ∈ Finset.Ico (T / b) N0, (An c - Sn c) ≤ b := by
    calc ∑ c ∈ Finset.Ico (T / b) N0, (An c - Sn c) ≤
          ∑ c ∈ Finset.Ico (T / b) N0, (if T / b = c then (b : ℝ) else 0) := by
          refine Finset.sum_le_sum fun c hc => ?_
          split_ifs with hcq
          · linarith [hAn c, hS c, hB0 c]
          · have hgt : T / b < c := lt_of_le_of_ne (Finset.mem_Ico.mp hc).1 hcq
            have hTc : T ≤ c * b := by
              have h3 := Nat.lt_div_mul_add (a := T) hb0
              have h4 : (T / b + 1) * b ≤ c * b := Nat.mul_le_mul_right _ hgt
              nlinarith
            rw [hAn0 c hTc]
            linarith [hS c, hB0 c]
      _ ≤ b := by
          rw [Finset.sum_ite_eq]
          split_ifs <;> simp
  linarith


private theorem sum_range_pow_succ_le {M : ℕ} (hM : 2 ≤ M) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, M ^ (k + 1) ≤ 2 * M ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ M n]
    have ih := sum_range_pow_succ_le hM n
    have : 2 * M ^ n ≤ M ^ n * M := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hM
    linarith

-- The block sizes of all levels but the deepest sum to at most twice the largest.
private theorem sum_pow_sub_le {M : ℕ} (hM : 2 ≤ M) (n : ℕ) :
    ∑ k : Fin n, M ^ (n - k) ≤ 2 * M ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun k => M ^ (n - k)) n]
  have hrefl : ∑ k ∈ Finset.range n, M ^ (n - k) = ∑ k ∈ Finset.range n, M ^ (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k => M ^ (k + 1)) n]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    congr 1
    omega
  rw [hrefl]
  exact sum_range_pow_succ_le hM n

-- The path mixture lemma for the learner of TreeSwap, which needs no measurability.
theorem treeSwapLearner_swapRegret_le [DecidableEq K] [Nonempty K] {F : Set (K → ℝ)}
    (hF : Convex ℝ F) (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K) {M d T : ℕ} (hM : 2 ≤ M) (hd : 1 ≤ d)
    (hTmin : M ^ (d - 1) ≤ T) (hTmax : T ≤ M ^ d) {ε : ℝ}
    (hreg : ∀ (ξ : Ξ) (ls : Fin M → K → ℝ), (∀ j, ls j ∈ F) →
      externalRegret (fun j : Fin M => (A ξ ((List.ofFn ls).take j)).weights) ls ≤ ε * M)
    (seed : Fin d → ℕ → Ξ) (loss : Fin T → K → ℝ) (hloss : ∀ t, loss t ∈ F) :
    swapRegret (fun t : Fin T => ⇑(treeSwapLearner A M d hd seed ((List.ofFn loss).take t)).weights)
      loss ≤ T * (ε + 3 / d) := by
  have hM0 : 0 < M := by omega
  have hT1 : 1 ≤ T := le_trans (Nat.one_le_pow _ _ hM0) hTmin
  have hd0 : 0 < d := hd
  -- The extended losses.
  set ℓ := extLoss loss with hℓdef
  have hℓF : ∀ t < T, ℓ t ∈ F := fun t ht => by simp [hℓdef, extLoss, ht, hloss]
  have hℓ0 : ∀ t, T ≤ t → ℓ t = 0 := fun t ht => by simp [hℓdef, extLoss, not_lt.mpr ht]
  have hℓ01 : ∀ t a, 0 ≤ ℓ t a ∧ ℓ t a ≤ 1 := by
    intro t a
    by_cases ht : t < T
    · exact hLoss _ (hℓF t ht) a
    · rw [hℓ0 t (not_lt.mp ht)]
      simp
  -- `ε` is nonnegative, as the regret of any learner on a constant sequence is.
  have hε : 0 ≤ ε := by
    let l := loss ⟨0, hT1⟩
    let ξ := seed ⟨0, hd0⟩ 0
    have h := hreg ξ (fun _ => l) (fun _ => hloss _)
    have hnn : 0 ≤ externalRegret (fun j : Fin M =>
        ⇑(A ξ ((List.ofFn fun _ : Fin M => l).take j)).weights) (fun _ => l) := by
      unfold externalRegret expectedLoss cumulativeLoss
      obtain ⟨a0, -, ha0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a => l a)
      have h1 : ∀ j : Fin M, l a0 ≤
          ∑ a, (A ξ ((List.ofFn fun _ : Fin M => l).take j)).weights a * l a := by
        intro j
        have := inf'_le_sum_mul (isSimplex_weights (A ξ ((List.ofFn fun _ : Fin M => l).take j)))
          (fun a => l a) id
        rw [ha0] at this
        simpa using this
      have h2 : Finset.univ.inf' Finset.univ_nonempty (fun a => ∑ _j : Fin M, l a) ≤
          ∑ _j : Fin M, l a0 := Finset.inf'_le _ (Finset.mem_univ a0)
      linarith [Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h1 j]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
    nlinarith
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  set D : ℝ := ((d' + 1 : ℕ) : ℝ) with hD
  have hD0 : 0 < D := by rw [hD]; positivity
  set H := M ^ (d' + 1) with hH
  let G : Fin (d' + 1) → ℕ → K → ℝ := fun k c => levelPlay A M (d' + 1) seed ℓ k c
  let bl : Fin (d' + 1) → ℕ := fun k => treeSwapBlockSize M (d' + 1) k
  have hG : ∀ k c, IsSimplex (G k c) := fun k c => isSimplex_weights _
  -- The play of TreeSwap.
  set play : Fin T → K → ℝ := fun t =>
    ⇑(treeSwapLearner A M (d' + 1) hd seed ((List.ofFn loss).take t)).weights with hplaydef
  have hplay : ∀ (t : Fin T) a, play t a = (∑ k, G k (↑t / bl k) a) / D := by
    intro t a
    exact treeSwapLearner_take A hM0 (d' + 1) hd seed loss t.isLt a
  -- The best swap.
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun δ : K → K => ∑ t, ∑ a, play t a * loss t (δ a))
  -- The per-level losses over the `M ^ d` leaves.
  let Al : Fin (d' + 1) → ℝ := fun k =>
    ∑ t ∈ Finset.range H, ∑ a, G k (t / bl k) a * ℓ t a
  let Sl : Fin (d' + 1) → ℝ := fun k =>
    ∑ t ∈ Finset.range H, ∑ a, G k (t / bl k) a * ℓ t (φ a)
  have hsr : swapRegret play loss = (∑ k, (Al k - Sl k)) / D := by
    have e1 : swapRegret play loss = ∑ t, ∑ a, play t a * (loss t a - loss t (φ a)) := by
      unfold swapRegret expectedLoss
      rw [hφ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    let f : ℕ → ℝ := fun t => ∑ a, ((∑ k, G k (t / bl k) a) / D) * (ℓ t a - ℓ t (φ a))
    have e2 : ∑ t, ∑ a, play t a * (loss t a - loss t (φ a)) = ∑ t ∈ Finset.range T, f t := by
      rw [← Fin.sum_univ_eq_sum_range f T]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hlt : extLoss loss ↑t = loss t := by simp [extLoss, t.isLt]
      simp only [f, hplay, ← hℓdef, ← hlt]
    have e3 : ∑ t ∈ Finset.range T, f t = ∑ t ∈ Finset.range H, f t := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr hTmax) fun t _ ht => ?_
      have : T ≤ t := by simpa using ht
      simp [f, hℓ0 t this]
    have e4 : ∑ t ∈ Finset.range H, f t = (∑ k, (Al k - Sl k)) / D := by
      have hk : ∀ k, Al k - Sl k =
          ∑ t ∈ Finset.range H, ∑ a, G k (t / bl k) a * (ℓ t a - ℓ t (φ a)) := by
        intro k
        simp only [Al, Sl]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_div]
      simp only [f]
      calc ∑ t ∈ Finset.range H, ∑ a, (∑ k, G k (t / bl k) a) / D * (ℓ t a - ℓ t (φ a))
          = ∑ t ∈ Finset.range H, ∑ a, ∑ k, G k (t / bl k) a * (ℓ t a - ℓ t (φ a)) / D := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_div, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
        _ = ∑ t ∈ Finset.range H, ∑ k, ∑ a, G k (t / bl k) a * (ℓ t a - ℓ t (φ a)) / D :=
            Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = ∑ k, ∑ t ∈ Finset.range H, ∑ a, G k (t / bl k) a * (ℓ t a - ℓ t (φ a)) / D :=
            Finset.sum_comm
        _ = ∑ k, (∑ t ∈ Finset.range H, ∑ a, G k (t / bl k) a * (ℓ t a - ℓ t (φ a))) / D := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.sum_div]
    rw [e1, e2, e3, e4]
  -- Telescoping over the levels.
  have htel : ∑ k, (Al k - Sl k) =
      Al 0 - Sl (Fin.last d') + ∑ k : Fin d', (Al k.succ - Sl k.castSucc) := by
    rw [Finset.sum_sub_distrib, Fin.sum_univ_succ Al, Fin.sum_univ_castSucc Sl,
      Finset.sum_sub_distrib]
    ring
  -- The root level loses at most `T`.
  have hA0 : Al 0 ≤ T := by
    have e : Al 0 = ∑ t ∈ Finset.range T, ∑ a, G 0 (t / bl 0) a * ℓ t a := by
      refine (Finset.sum_subset (Finset.range_subset_range.mpr hTmax) fun t _ ht => ?_).symm
      have : T ≤ t := by simpa using ht
      simp [hℓ0 t this]
    rw [e]
    calc ∑ t ∈ Finset.range T, ∑ a, G 0 (t / bl 0) a * ℓ t a ≤
          ∑ t ∈ Finset.range T, (1 : ℝ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          obtain ⟨h0, h1⟩ := (isSimplex_iff _).mp (hG 0 (t / bl 0))
          calc ∑ a, G 0 (t / bl 0) a * ℓ t a ≤ ∑ a, G 0 (t / bl 0) a * 1 :=
                Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hℓ01 t a).2 (h0 a)
            _ = 1 := by simp [h1]
      _ = T := by simp
  -- The deepest level's swapped loss is nonnegative.
  have hSl : 0 ≤ Sl (Fin.last d') := by
    refine Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun a _ => ?_
    obtain ⟨h0, -⟩ := (isSimplex_iff _).mp (hG (Fin.last d') (t / bl (Fin.last d')))
    exact mul_nonneg (h0 a) (hℓ01 _ _).1
  -- Consecutive levels.
  have hpair : ∀ k : Fin d', Al k.succ - Sl k.castSucc ≤ ε * T + bl k.castSucc := by
    intro k
    have hk := k.isLt
    have hbs : bl k.castSucc = M ^ (d' - k) := by
      simp only [bl, treeSwapBlockSize, Fin.val_castSucc]
      congr 1
      omega
    have hbs' : bl k.succ = M ^ (d' - k - 1) := by
      simp only [bl, treeSwapBlockSize, Fin.val_succ]
      congr 1
      omega
    have hb : bl k.castSucc = bl k.succ * M := by
      rw [hbs, hbs', ← pow_succ]
      congr 1
      omega
    have hHN : H = M ^ ((k : ℕ) + 1) * bl k.castSucc := by
      rw [hbs, hH, ← pow_add]
      congr 1
      omega
    have hrs : treeSwapRestartSize M (d' + 1) k.succ = bl k.castSucc := by
      simp [bl, treeSwapRestartSize, treeSwapBlockSize]
    have hnode : ∀ c j, j < M → G k.succ (c * M + j) =
        ⇑(A (seed k.succ c) ((List.ofFn fun j : Fin M =>
          blockAvg ℓ (bl k.succ) (c * bl k.castSucc + j * bl k.succ)).take j)).weights := by
      intro c j hj
      have hcj : (c * M + j) / M = c := add_div_of_lt hj
      have hcj' : (c * M + j) % M = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simp only [G, levelPlay, hcj, hcj', hrs]
      rfl
    have h := pair_bound hF hLoss A (b := bl k.castSucc) (b' := bl k.succ)
      (N0 := M ^ ((k : ℕ) + 1)) hM0 (treeSwapBlockSize_pos hM0 _ _) hb (by rw [← hHN]; exact hTmax)
      hε hreg ℓ hℓF hℓ0 (G k.castSucc) (G k.succ) (hG k.castSucc) (hG k.succ) (seed k.succ)
      hnode φ
    rw [← hHN] at h
    exact h
  -- The block sizes of all levels but the deepest sum to at most `2 T`.
  have hbsum : (∑ k : Fin d', (bl k.castSucc : ℝ)) ≤ 2 * T := by
    have e : ∀ k : Fin d', bl k.castSucc = M ^ (d' - k) := by
      intro k
      simp only [bl, treeSwapBlockSize, Fin.val_castSucc]
      congr 1
      omega
    have h1 := sum_pow_sub_le hM d'
    have h2 : M ^ d' ≤ T := by simpa using hTmin
    have h3 : ∑ k : Fin d', bl k.castSucc ≤ 2 * T := by
      rw [Finset.sum_congr rfl fun k _ => e k]
      omega
    exact_mod_cast h3
  -- Assemble.
  have htot : ∑ k, (Al k - Sl k) ≤ 3 * T + d' * (ε * T) := by
    rw [htel]
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hpair k
    rw [Finset.sum_add_distrib] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  rw [hsr, div_le_iff₀ hD0]
  have hεT : 0 ≤ ε * T := mul_nonneg hε (Nat.cast_nonneg _)
  have hDd : D = d' + 1 := by rw [hD]; push_cast; ring
  rw [hDd] at hD0 ⊢
  have : (T : ℝ) * (ε + 3 / ((d' : ℝ) + 1)) * ((d' : ℝ) + 1) = T * ε * (d' + 1) + 3 * T := by
    field_simp
  rw [this]
  nlinarith


/-- **TreeSwap path mixture lemma, pathwise form.** Let $K$ be a finite nonempty set of actions and
$F$ a set of loss vectors $K\to[0,1]$ closed under convex combinations. Let $A$ be a learner, which
recommends a distribution $A(\xi,h)$ on $K$ from a seed $\xi$ and a history $h$ of losses, and which
is an external-regret learner as TreeSwap's construction takes it: measurable in its seed and
history, with expected external regret at most $R(n)$ after $n$ rounds against every measurable
adaptive adversary with losses in $F$, for seeds drawn from a law $\mu$. Suppose that for every seed
$\xi$ and every sequence of $M$ losses $\ell_1,\ldots,\ell_M$ in $F$, the external regret of $A$ on
it, $\sum_j\sum_a q_j(a)\ell_j(a)-\min_{a\in K}\sum_j\ell_j(a)$ with
$q_j=A(\xi,(\ell_1,\ldots,\ell_{j-1}))$, is at most $\varepsilon M$. Let $M\ge2$, $d\ge1$ and
$M^{d-1}\le T\le M^d$. Then for every bank of seeds for the instances of $A$ and every sequence of
losses $\ell_1,\ldots,\ell_T$ in $F$, the distributions $p_1,\ldots,p_T$ that TreeSwap plays on it,
$p_t$ after the losses of the rounds before $t$, have swap regret
$\sum_t\sum_a p_t(a)\ell_t(a)-\min_{\phi:K\to K}\sum_t\sum_a p_t(a)\ell_t(\phi(a))$ at most
$T(\varepsilon+3/d)$.

Source's version: Dagan, Daskalakis, Fishelson and Golowich state this for a countable set of
actions and a class of utilities in $[0,1]$ closed under convex combinations, for a learner that
plays distributions and whose normalized external regret over $M$ rounds is at most $\varepsilon$
for every sequence of utilities an adaptive adversary chooses; here the set of actions is finite,
losses replace utilities, and the learner has a seed, with the bound for every seed, and, as
TreeSwap's construction takes it, the learner is measurable with an expected-regret guarantee, which
the source does not assume.

Source: Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich, *From external to swap regret 2.0:
an efficient reduction for large action spaces*, STOC 2024, Theorem 1.1 (for $T=M^d$) and
Algorithm 1; the full version, arXiv:2310.19786v4 (the version read): Section 3, Assumption 1,
Algorithm 1 and Theorem 3.1 with its proof. -/
theorem treeSwap_swapRegret_le {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [MeasurableSpace Ξ] (F : Set (K → ℝ)) (hF : Convex ℝ F)
    (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (R : ℕ → ℝ)
    (hA : HasExpectedExternalRegret F A μ R) (M d T : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d)
    (hTmin : M ^ (d - 1) ≤ T) (hTmax : T ≤ M ^ d) (ε : ℝ)
    (hreg : ∀ (ξ : Ξ) (ls : Fin M → K → ℝ), (∀ j, ls j ∈ F) →
      externalRegret (fun j : Fin M => (A ξ ((List.ofFn ls).take j)).weights) ls ≤ ε * M)
    (seed : Fin d → ℕ → Ξ) (loss : Fin T → K → ℝ) (hloss : ∀ t, loss t ∈ F) :
    swapRegret (fun t : Fin T =>
        ⇑((treeSwap F hF hLoss A μ R hA M d T hM hd
          (le_trans (Nat.one_le_pow _ _ (by omega)) hTmin) hTmax).1 seed
          ((List.ofFn loss).take t)).weights) loss ≤ T * (ε + 3 / d) :=
  treeSwapLearner_swapRegret_le hF hLoss A hM hd hTmin hTmax hreg seed loss hloss


/-! ### The expected swap regret -/

omit [Fintype K] in
-- The interaction after `n` rounds has `n` rounds.
theorem regretInteraction_length {Ξ' Ω : Type*} [Fintype K]
    (P : Ξ' → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ) (ξ : Ξ') (ω : Ω) :
    ∀ n, (regretInteraction P B ξ ω n).length = n
  | 0 => rfl
  | n + 1 => by simp [regretInteraction, regretInteraction_length P B ξ ω n]

omit [Fintype K] in
-- Round `t` of the interaction: the learner's recommendation after the first `t` rounds and the
-- adversary's response.
theorem regretInteraction_getD {Ξ' Ω : Type*} [Fintype K]
    (P : Ξ' → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ) (ξ : Ξ') (ω : Ω) :
    ∀ n t, t < n → (regretInteraction P B ξ ω n).getD t (0, 0) =
      (⇑(P ξ ((regretInteraction P B ξ ω t).map Prod.snd)).weights,
        B ω (regretInteraction P B ξ ω t)
          ⇑(P ξ ((regretInteraction P B ξ ω t).map Prod.snd)).weights)
  | 0, t, h => absurd h (Nat.not_lt_zero t)
  | n + 1, t, h => by
    simp only [regretInteraction]
    by_cases htn : t < n
    · rw [List.getD_append _ _ _ _ (by rw [regretInteraction_length]; exact htn)]
      exact regretInteraction_getD P B ξ ω n t htn
    · have htn' : t = n := by omega
      subst htn'
      rw [List.getD_append_right _ _ _ _ (by rw [regretInteraction_length]),
        regretInteraction_length]
      simp

omit [Fintype K] in
-- The interaction after `t` rounds, as the list of its rounds.
theorem regretInteraction_eq_ofFn {Ξ' Ω : Type*} [Fintype K]
    (P : Ξ' → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ) (ξ : Ξ') (ω : Ω) (t : ℕ) :
    regretInteraction P B ξ ω t =
      List.ofFn fun s : Fin t => (regretInteraction P B ξ ω t).getD s (0, 0) := by
  apply List.ext_getElem
  · simp [regretInteraction_length]
  · intro s h1 h2
    simp [List.getD_eq_getElem?_getD, h1]

-- The minimum over a finite set of measurable functions is measurable.
private theorem measurable_inf'_fun {δ ι : Type*} [MeasurableSpace δ] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → δ → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun x => s.inf' hs fun i => f i x := by
  have h : (fun x => s.inf' hs fun i => f i x) = s.inf' hs f := by
    funext x
    rw [Finset.inf'_apply]
  rw [h]
  exact Finset.inf'_induction hs f (fun _ ha _ hb => ha.inf hb) hf

-- Swap regret is measurable in the play and the losses.
theorem swapRegret_measurable [DecidableEq K] [Nonempty K] (T : ℕ) :
    Measurable fun z : (Fin T → K → ℝ) × (Fin T → K → ℝ) => swapRegret z.1 z.2 := by
  have h1 : ∀ (t : Fin T) (a : K),
      Measurable fun z : (Fin T → K → ℝ) × (Fin T → K → ℝ) => z.1 t a :=
    fun t a => (measurable_pi_apply a).comp ((measurable_pi_apply t).comp measurable_fst)
  have h2 : ∀ (t : Fin T) (a : K),
      Measurable fun z : (Fin T → K → ℝ) × (Fin T → K → ℝ) => z.2 t a :=
    fun t a => (measurable_pi_apply a).comp ((measurable_pi_apply t).comp measurable_snd)
  unfold swapRegret expectedLoss
  refine Measurable.sub ?_ ?_
  · exact Finset.measurable_sum _ fun t _ =>
      Finset.measurable_sum _ fun a _ => (h1 t a).mul (h2 t a)
  · exact measurable_inf'_fun _ fun δ _ => Finset.measurable_sum _ fun t _ =>
      Finset.measurable_sum _ fun a _ => (h1 t a).mul (h2 t (δ a))

-- The rounds of the interaction are measurable in the two seeds.
theorem regretInteraction_measurable {Ξ' Ω : Type*} [MeasurableSpace Ξ'] [MeasurableSpace Ω]
    (F : Set (K → ℝ)) (P : Ξ' → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (hP : IsMeasurableRegretLearner P)
    (B : Ω → List ((K → ℝ) × (K → ℝ)) → (K → ℝ) → K → ℝ) (hB : IsRegretAdversary F B) :
    ∀ t (a : K),
      Measurable (fun x : Ξ' × Ω =>
        (P x.1 ((regretInteraction P B x.1 x.2 t).map Prod.snd)).weights a) ∧
      Measurable (fun x : Ξ' × Ω => B x.2 (regretInteraction P B x.1 x.2 t)
        ⇑(P x.1 ((regretInteraction P B x.1 x.2 t).map Prod.snd)).weights a) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    -- The rounds before `t`.
    let pr : Fin t → Ξ' × Ω → K → ℝ := fun s x =>
      ⇑(P x.1 ((regretInteraction P B x.1 x.2 s).map Prod.snd)).weights
    let br : Fin t → Ξ' × Ω → K → ℝ := fun s x =>
      B x.2 (regretInteraction P B x.1 x.2 s) (pr s x)
    have hpr : ∀ s : Fin t, Measurable (pr s) :=
      fun s => Measurable.of_eval fun a => (ih s s.isLt a).1
    have hbr : ∀ s : Fin t, Measurable (br s) :=
      fun s => Measurable.of_eval fun a => (ih s s.isLt a).2
    have hhist : ∀ x : Ξ' × Ω, regretInteraction P B x.1 x.2 t =
        List.ofFn fun s : Fin t => (pr s x, br s x) := by
      intro x
      rw [regretInteraction_eq_ofFn P B x.1 x.2 t]
      congr 1
      funext s
      exact regretInteraction_getD P B x.1 x.2 t s s.isLt
    have hsnd : ∀ x : Ξ' × Ω, (regretInteraction P B x.1 x.2 t).map Prod.snd =
        List.ofFn fun s : Fin t => br s x := by
      intro x
      rw [hhist x, List.map_ofFn]
      rfl
    have hp : ∀ a : K, Measurable fun x : Ξ' × Ω =>
        (P x.1 ((regretInteraction P B x.1 x.2 t).map Prod.snd)).weights a := by
      intro a
      have hm : Measurable fun x : Ξ' × Ω => (x.1, fun s : Fin t => br s x) :=
        measurable_fst.prodMk (Measurable.of_eval fun s => hbr s)
      have hc : Measurable ((fun y : Ξ' × (Fin t → K → ℝ) => (P y.1 (List.ofFn y.2)).weights a) ∘
          fun x : Ξ' × Ω => (x.1, fun s : Fin t => br s x)) := (hP t a).comp hm
      have he : (fun x : Ξ' × Ω =>
          (P x.1 ((regretInteraction P B x.1 x.2 t).map Prod.snd)).weights a) =
          ((fun y : Ξ' × (Fin t → K → ℝ) => (P y.1 (List.ofFn y.2)).weights a) ∘
            fun x : Ξ' × Ω => (x.1, fun s : Fin t => br s x)) := by
        funext x
        simp only [Function.comp, hsnd x]
      rw [he]
      exact hc
    refine fun a => ⟨hp a, ?_⟩
    let g : Ξ' × Ω → Ω × ((Fin t → (K → ℝ) × (K → ℝ)) × (K → ℝ)) := fun x =>
      (x.2, ((fun s : Fin t => (pr s x, br s x)),
        fun a' => (P x.1 ((regretInteraction P B x.1 x.2 t).map Prod.snd)).weights a'))
    have hm : Measurable g :=
      measurable_snd.prodMk ((Measurable.of_eval fun s => (hpr s).prodMk (hbr s)).prodMk
        (Measurable.of_eval fun a' => hp a'))
    have hc : Measurable ((fun z : Ω × ((Fin t → (K → ℝ) × (K → ℝ)) × (K → ℝ)) =>
        B z.1 (List.ofFn z.2.1) z.2.2 a) ∘ g) := (hB.2 t a).comp hm
    have he : (fun x : Ξ' × Ω => B x.2 (regretInteraction P B x.1 x.2 t)
        ⇑(P x.1 ((regretInteraction P B x.1 x.2 t).map Prod.snd)).weights a) =
        ((fun z : Ω × ((Fin t → (K → ℝ) × (K → ℝ)) × (K → ℝ)) =>
          B z.1 (List.ofFn z.2.1) z.2.2 a) ∘ g) := by
      funext x
      simp only [Function.comp, g, ← hhist x]
    rw [he]
    exact hc


-- Swap regret is nonnegative: the identity is a remapping.
theorem swapRegret_nonneg [DecidableEq K] [Nonempty K] {T : ℕ} (play loss : Fin T → K → ℝ) :
    0 ≤ swapRegret play loss := by
  unfold swapRegret expectedLoss
  have h := Finset.inf'_le (fun δ : K → K => ∑ t, ∑ a, play t a * loss t (δ a))
    (Finset.mem_univ (id : K → K))
  simp only [id] at h
  linarith

/-- **TreeSwap path mixture lemma, expected form.** Let $K$ be a finite nonempty set of actions and
$F$ a set of loss vectors $K\to[0,1]$ closed under convex combinations. Let $A$ be a learner, which
recommends a distribution $A(\xi,h)$ on $K$ from a seed $\xi$ and a history $h$ of losses, and which
is an external-regret learner as TreeSwap's construction takes it: measurable in its seed and
history, with expected external regret at most $R(n)$ after $n$ rounds against every measurable
adaptive adversary with losses in $F$, for seeds drawn from a law $\mu$. Suppose that for every seed
$\xi$ and every sequence of $M$ losses $\ell_1,\ldots,\ell_M$ in $F$, the external regret of $A$ on
it, $\sum_j\sum_a q_j(a)\ell_j(a)-\min_{a\in K}\sum_j\ell_j(a)$ with
$q_j=A(\xi,(\ell_1,\ldots,\ell_{j-1}))$, is at most $\varepsilon M$. Let $M\ge2$, $d\ge1$ and
$M^{d-1}\le T\le M^d$. Then for every law of the bank of seeds for the instances of $A$, TreeSwap
has expected normalized swap regret at most $\varepsilon+3/d$ after $T$ rounds: $T\ge1$, TreeSwap's
learner is measurable in the bank of seeds and the history, and for every adaptive adversary that
chooses the loss of each round in $F$, measurably in its own seed, the history of play and losses
and the current distribution, with its seed drawn from any law and independently of the bank of
seeds, the swap regret
$\sum_t\sum_a p_t(a)\ell_t(a)-\min_{\phi:K\to K}\sum_t\sum_a p_t(a)\ell_t(\phi(a))$ of the
distributions $p_t$ that TreeSwap plays and the losses $\ell_t$ over the $T$ rounds, divided by $T$,
is integrable with expectation at most $\varepsilon+3/d$.

Source: derived here, from the bound of Y. Dagan, C. Daskalakis, M. Fishelson and N. Golowich,
*From external to swap regret 2.0: an efficient reduction for large action spaces*, STOC 2024;
the full version, arXiv:2310.19786v4 (the version read): Section 3, Theorem 3.1, which holds for
every sequence of losses. -/
theorem treeSwap_hasExpectedSwapRegret {K Ξ : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [MeasurableSpace Ξ] (F : Set (K → ℝ)) (hF : Convex ℝ F)
    (hLoss : ∀ l ∈ F, ∀ a, l a ∈ Set.Icc (0 : ℝ) 1)
    (A : Ξ → List (K → ℝ) → Convexity.StdSimplex ℝ K)
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (R : ℕ → ℝ)
    (hA : HasExpectedExternalRegret F A μ R) (M d T : ℕ) (hM : 2 ≤ M) (hd : 1 ≤ d)
    (hTmin : M ^ (d - 1) ≤ T) (hTmax : T ≤ M ^ d) (ε : ℝ)
    (hreg : ∀ (ξ : Ξ) (ls : Fin M → K → ℝ), (∀ j, ls j ∈ F) →
      externalRegret (fun j : Fin M => (A ξ ((List.ofFn ls).take j)).weights) ls ≤ ε * M)
    (ν : Measure (Fin d → ℕ → Ξ)) [IsProbabilityMeasure ν] :
    HasExpectedSwapRegret F (treeSwap F hF hLoss A μ R hA M d T hM hd
      (le_trans (Nat.one_le_pow _ _ (by omega)) hTmin) hTmax).1 ν T (ε + 3 / d) := by
  have hT1 : 1 ≤ T := le_trans (Nat.one_le_pow _ _ (by omega)) hTmin
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  set TS := treeSwap F hF hLoss A μ R hA M d T hM hd hT1 hTmax with hTS
  have hPm : IsMeasurableRegretLearner TS.1 := TS.2.1
  have hPeq : TS.1 = treeSwapLearner A M d hd := rfl
  refine ⟨hT1, hPm, fun Ω _ ν' _ B hB => ?_⟩
  intro regret
  -- The rounds of the interaction.
  let pr : ℕ → (Fin d → ℕ → Ξ) × Ω → K → ℝ := fun s x =>
    ⇑(TS.1 x.1 ((regretInteraction TS.1 B x.1 x.2 s).map Prod.snd)).weights
  let br : ℕ → (Fin d → ℕ → Ξ) × Ω → K → ℝ := fun s x =>
    B x.2 (regretInteraction TS.1 B x.1 x.2 s) (pr s x)
  have hround : ∀ x (t : Fin T),
      (regretInteraction TS.1 B x.1 x.2 T).getD t (0, 0) = (pr t x, br t x) :=
    fun x t => regretInteraction_getD TS.1 B x.1 x.2 T t t.isLt
  have hreg_eq : ∀ x, regret x =
      swapRegret (fun t : Fin T => pr t x) (fun t : Fin T => br t x) / T := by
    intro x
    simp only [regret, hround]
  -- The regret is measurable.
  have hmeas : Measurable regret := by
    have h1 : Measurable fun x : (Fin d → ℕ → Ξ) × Ω =>
        ((fun t : Fin T => pr t x), (fun t : Fin T => br t x)) :=
      (Measurable.of_eval fun (t : Fin T) => Measurable.of_eval fun a =>
        (regretInteraction_measurable F TS.1 hPm B hB (t : ℕ) a).1).prodMk
      (Measurable.of_eval fun (t : Fin T) => Measurable.of_eval fun a =>
        (regretInteraction_measurable F TS.1 hPm B hB (t : ℕ) a).2)
    have h2 : Measurable ((fun z : (Fin T → K → ℝ) × (Fin T → K → ℝ) =>
        swapRegret z.1 z.2 / (T : ℝ)) ∘ fun x : (Fin d → ℕ → Ξ) × Ω =>
          ((fun t : Fin T => pr t x), (fun t : Fin T => br t x))) :=
      ((swapRegret_measurable T).div_const _).comp h1
    have he : regret = ((fun z : (Fin T → K → ℝ) × (Fin T → K → ℝ) =>
        swapRegret z.1 z.2 / (T : ℝ)) ∘ fun x : (Fin d → ℕ → Ξ) × Ω =>
          ((fun t : Fin T => pr t x), (fun t : Fin T => br t x))) := by
      funext x
      rw [hreg_eq x]
      rfl
    rw [he]
    exact h2
  -- The losses are in `F`, and the plays are TreeSwap's on the prefixes of the losses.
  have hbrF : ∀ s x, br s x ∈ F := fun s x => hB.1 _ _ _
  have hplays : ∀ x (t : Fin T), pr t x =
      ⇑(treeSwapLearner A M d hd x.1 ((List.ofFn fun s : Fin T => br s x).take t)).weights := by
    intro x t
    have hpre : (regretInteraction TS.1 B x.1 x.2 t).map Prod.snd =
        (List.ofFn fun s : Fin T => br s x).take t := by
      apply List.ext_getElem
      · simp [regretInteraction_length, t.isLt.le]
      · intro j h1 h2
        have hj : j < t := by simpa [regretInteraction_length] using h1
        have hg := regretInteraction_getD TS.1 B x.1 x.2 t j hj
        simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn]
        rw [← List.getD_eq_getElem _ (0, 0) (by rw [regretInteraction_length]; exact hj), hg]
    simp only [pr]
    rw [hpre]
    rfl
  -- The pointwise bound.
  have hbound : ∀ x, regret x ≤ ε + 3 / d := by
    intro x
    rw [hreg_eq x]
    have h := treeSwapLearner_swapRegret_le hF hLoss A hM hd hTmin hTmax hreg x.1
      (fun s : Fin T => br s x) (fun s => hbrF s x)
    have heq : (fun t : Fin T => pr t x) = fun t : Fin T =>
        ⇑(treeSwapLearner A M d hd x.1 ((List.ofFn fun s : Fin T => br s x).take t)).weights :=
      funext (hplays x)
    rw [heq, div_le_iff₀ hTpos]
    linarith
  have hnn : ∀ x, 0 ≤ regret x := fun x => by
    rw [hreg_eq x]
    exact div_nonneg (swapRegret_nonneg _ _) hTpos.le
  have hint : Integrable regret (ν.prod ν') :=
    Integrable.of_bound hmeas.aestronglyMeasurable (ε + 3 / d) (Filter.Eventually.of_forall
      fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]; exact hbound x)
  refine ⟨hint, ?_⟩
  calc ∫ x, regret x ∂(ν.prod ν') ≤ ∫ _x, (ε + 3 / d : ℝ) ∂(ν.prod ν') :=
        integral_mono hint (integrable_const _) hbound
    _ = ε + 3 / d := by simp


end MathlibExt.GameTheory.Regret
