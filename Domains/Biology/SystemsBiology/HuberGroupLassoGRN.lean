/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.HuberLoss
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination

/-! # Huber group lasso for shared-topology time courses

A coefficient block stores the strengths of one regulator–target pair across datasets. The
row criterion fits one target; its sum over targets fits the network. Block support is a
union of dataset supports. Identical off-diagonal supports are a separate modeling assumption.
-/

@[expose] public section

namespace GeneNetwork.HuberGroupLasso

open MathlibExt.Analysis.Convex.FinsetSum
open Set
open scoped NNReal

/-- For `m` datasets with `n k` transitions each, the weight of dataset `k` is its transition
count divided by the total count. When the total is zero, real division gives zero.

Sources: Liu, Wu and Zhang (2014), text after Eq. (6), doi:10.1186/1752-0509-8-S3-S1. -/
noncomputable def datasetWeight {m : ℕ} (n : Fin m → ℕ) (k : Fin m) : ℝ :=
  (n k : ℝ) / (∑ d, (n d : ℝ))

/-- For `p` regulators, `m` datasets with `n k` observations, predictors `X k j l`, responses
`y k j`, and nonnegative threshold `δ` and penalty `lam`, the one-target criterion is
`∑ k, w k * ∑ j, Hδ(y k j − ∑ l, B l k * X k j l) + lam * ∑ l, ‖B l‖₂`.
Here `w k = n k / ∑ d, n d` (zero for a zero total), and the `m` coordinates of `B l` are
strengths for regulator `l`. The penalty sums over regulators, not observations.

Sources: Liu, Wu and Zhang (2014), Eqs. (7)–(10), doi:10.1186/1752-0509-8-S3-S1;
the regulator-group index follows Eq. (7) and the block decomposition preceding Eq. (9). -/
noncomputable def rowObjective {m p : ℕ} (n : Fin m → ℕ)
    (X : (k : Fin m) → Fin (n k) → Fin p → ℝ) (y : (k : Fin m) → Fin (n k) → ℝ)
    (δ lam : ℝ≥0) (B : Fin p → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (∑ k, datasetWeight n k * ∑ j, Real.huberLoss δ (y k j - ∑ l, B l k * X k j l)) +
    lam * ∑ l, ‖B l‖

/-- For `p` genes and `m` time courses `T`, dataset `k` contains `n k + 1` consecutive
observations. The Huber group-lasso objective sums the weighted robust regression criteria
over targets: at each transition it predicts target `i` at the next time from all genes at
the previous time using `A i l k`. Both tuning parameters are nonnegative; the group penalty
sums the Euclidean norms across datasets for all ordered pairs, including diagonal pairs.
Weights are relative transition counts, zero if there are no transitions.

Sources: Liu, Wu and Zhang (2014), Eqs. (5), (7)–(9), doi:10.1186/1752-0509-8-S3-S1. -/
noncomputable def objective {m p : ℕ} (n : Fin m → ℕ)
    (T : (k : Fin m) → Fin (n k + 1) → Fin p → ℝ) (δ lam : ℝ≥0)
    (A : Fin p → Fin p → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, rowObjective n (fun k j ↦ T k j.castSucc) (fun k j ↦ T k j.succ i) δ lam (A i)

private theorem weight_nonneg {m : ℕ} (n : Fin m → ℕ) (k : Fin m) : 0 ≤ datasetWeight n k := by
  unfold datasetWeight
  positivity

/-- For any finite real predictor and response arrays, any coefficient blocks and nonnegative
threshold and penalty, the one-target Huber group-lasso criterion is nonnegative, including
when some or all datasets have zero transitions.

Sources: Derived from Liu, Wu and Zhang (2014), Eqs. (7)–(10), doi:10.1186/1752-0509-8-S3-S1. -/
theorem rowObjective_nonneg {m p : ℕ} (n : Fin m → ℕ)
    (X : (k : Fin m) → Fin (n k) → Fin p → ℝ) (y : (k : Fin m) → Fin (n k) → ℝ)
    (δ lam : ℝ≥0) (B : Fin p → EuclideanSpace ℝ (Fin m)) : 0 ≤ rowObjective n X y δ lam B :=
  add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (weight_nonneg n k)
    (Finset.sum_nonneg fun _ _ ↦ Real.huberLoss_nonneg _ _))
    (mul_nonneg lam.coe_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))

/-- With any finite real predictor and response arrays and nonnegative threshold and penalty,
the one-target Huber group-lasso criterion is convex on the entire coefficient space. No
rank or common-support assumption on the coefficient blocks is needed.

Sources: Liu, Wu and Zhang (2014), doi:10.1186/1752-0509-8-S3-S1.
Convexity derived here from Eqs. (7)–(10). -/
theorem convexOn_rowObjective {m p : ℕ} (n : Fin m → ℕ)
    (X : (k : Fin m) → Fin (n k) → Fin p → ℝ) (y : (k : Fin m) → Fin (n k) → ℝ)
    (δ lam : ℝ≥0) : ConvexOn ℝ univ (rowObjective n X y δ lam) := by
  let loss (k : Fin m) (j : Fin (n k)) (B : Fin p → EuclideanSpace ℝ (Fin m)) :=
    Real.huberLoss δ (y k j - ∑ l, B l k * X k j l)
  let fit (k : Fin m) (B : Fin p → EuclideanSpace ℝ (Fin m)) :=
    datasetWeight n k * ∑ j, loss k j B
  refine ConvexOn.add_groupNorm (F := EuclideanSpace ℝ (Fin m))
    (f := fun B ↦ ∑ k, fit k B) ?_ (fun l : Fin p ↦ LinearMap.proj l) lam
  refine convexOn_finset_sum (g := fit) convex_univ Finset.univ fun k _ ↦ ?_
  refine ConvexOn.smul (weight_nonneg n k) ?_
  refine convexOn_finset_sum (g := loss k) convex_univ Finset.univ fun j _ ↦ ?_
  refine ⟨convex_univ, ?_⟩
  intro U _ V _ a b ha hb hab
  change Real.huberLoss δ (y k j - ∑ l, (a * U l k + b * V l k) * X k j l) ≤ _
  have h : y k j - ∑ l, (a * U l k + b * V l k) * X k j l =
      a * (y k j - ∑ l, U l k * X k j l) + b * (y k j - ∑ l, V l k * X k j l) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    linear_combination -(y k j) * hab
  rw [h]
  exact (Real.convexOn_huberLoss δ).2 (mem_univ _) (mem_univ _) ha hb hab

/-- For finite time courses with any number of transitions, including zero, the whole-network
objective is nonnegative for arbitrary coefficients and nonnegative Huber threshold and penalty.

Sources: Derived from Liu, Wu and Zhang (2014), Eq. (7), doi:10.1186/1752-0509-8-S3-S1. -/
theorem objective_nonneg {m p : ℕ} (n : Fin m → ℕ)
    (T : (k : Fin m) → Fin (n k + 1) → Fin p → ℝ) (δ lam : ℝ≥0)
    (A : Fin p → Fin p → EuclideanSpace ℝ (Fin m)) : 0 ≤ objective n T δ lam A :=
  Finset.sum_nonneg fun _ _ ↦ rowObjective_nonneg ..

/-- For finite time courses with any number of transitions, including zero, the whole-network
Huber group-lasso objective is convex in the entire coefficient array for nonnegative threshold
and penalty.

Sources: Derived by row separation from Liu, Wu and Zhang (2014), Eqs. (7)–(10),
doi:10.1186/1752-0509-8-S3-S1. -/
theorem convexOn_objective {m p : ℕ} (n : Fin m → ℕ)
    (T : (k : Fin m) → Fin (n k + 1) → Fin p → ℝ) (δ lam : ℝ≥0) :
    ConvexOn ℝ univ (objective n T δ lam) := by
  let row (i : Fin p) (A : Fin p → Fin p → EuclideanSpace ℝ (Fin m)) :=
    rowObjective n (fun k j ↦ T k j.castSucc) (fun k j ↦ T k j.succ i) δ lam (A i)
  refine convexOn_finset_sum (g := row) convex_univ Finset.univ fun i _ ↦ ?_
  exact (convexOn_rowObjective n (fun k j ↦ T k j.castSucc) (fun k j ↦ T k j.succ i)
    δ lam).comp_linearMap (LinearMap.proj (φ := fun _ : Fin p ↦ Fin p → EuclideanSpace ℝ (Fin m)) i)

/-- An ordered pair `(i,l)` belongs to the inferred edge set when target `i` differs from
regulator `l` and their coefficient block over the `m` datasets has nonzero Euclidean norm.
Diagonal coefficients are penalized in the fit but excluded from the network topology.

Sources: Liu, Wu and Zhang (2014), Model following Eq. (4) and group penalty in Eq. (7),
doi:10.1186/1752-0509-8-S3-S1. -/
def edgeSupport {m p : ℕ} (A : Fin p → Fin p → EuclideanSpace ℝ (Fin m)) : Set (Fin p × Fin p) :=
  {e | e.1 ≠ e.2 ∧ ‖A e.1 e.2‖ ≠ 0}

/-- A network edge is active at group level exactly when it is off-diagonal and at least
one dataset has a nonzero coefficient there. This holds for all finite coefficient arrays,
without assuming equal dataset supports; an empty dataset index gives empty support.

Sources: Derived from Liu, Wu and Zhang (2014), Eq. (7), doi:10.1186/1752-0509-8-S3-S1. -/
theorem mem_edgeSupport_iff {m p : ℕ} (A : Fin p → Fin p → EuclideanSpace ℝ (Fin m))
    (i l : Fin p) : (i, l) ∈ edgeSupport A ↔ i ≠ l ∧ ∃ k, A i l k ≠ 0 := by
  classical
  change (i ≠ l ∧ ‖A i l‖ ≠ 0) ↔ _
  simp only [ne_eq, norm_eq_zero]
  apply and_congr_right
  intro _
  constructor
  · contrapose!
    intro h
    ext k
    exact h k
  · rintro ⟨k, hk⟩ h
    exact hk (by simp [h])

/-- A coefficient array has shared topology if any two datasets agree on whether each
off-diagonal coefficient vanishes. The magnitudes and signs of present edges need not agree.

Sources: This is the off-diagonal restriction of the shared-zero-pattern assumption of Liu, Wu
and Zhang (2014) following Eq. (5), consistent with their exclusion of self-regulation after
Eq. (4), doi:10.1186/1752-0509-8-S3-S1. -/
def SharedTopology {m p : ℕ} (A : Fin p → Fin p → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i l, i ≠ l → ∀ k d, A i l k = 0 ↔ A i l d = 0

/-- If the coefficient array has shared off-diagonal topology, group support agrees with
the off-diagonal nonzero pattern of any specified dataset. No equality of strengths is needed.

Sources: Derived from Liu, Wu and Zhang (2014), model following Eq. (5) and penalty in Eq. (7),
doi:10.1186/1752-0509-8-S3-S1. -/
theorem SharedTopology.mem_edgeSupport_iff {m p : ℕ}
    {A : Fin p → Fin p → EuclideanSpace ℝ (Fin m)} (h : SharedTopology A) (k : Fin m)
    (i l : Fin p) : (i, l) ∈ edgeSupport A ↔ i ≠ l ∧ A i l k ≠ 0 := by
  rw [GeneNetwork.HuberGroupLasso.mem_edgeSupport_iff]
  refine and_congr_right fun hil ↦ ⟨?_, fun hk ↦ ⟨k, hk⟩⟩
  rintro ⟨d, hd⟩ hk
  exact hd ((h i l hil k d).mp hk)

end GeneNetwork.HuberGroupLasso
