/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.PartitionedPangenome
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fitting a mixture to gene presence/absence patterns

We use the presence/absence matrix, independent-row mixture law, E-step posteriors,
triangular initialization, threshold assignment, and BIC/ICL of `PartitionedPangenome`.
The additions concern finite sums over patterns, the exact triangular profile, labels by
partition position, and the M-step in centroid–dispersion coordinates.

Source: G. Gautreau, A. Bazin, M. Gachet et al., “PPanGGOLiN: depicting microbial
diversity via a partitioned pangenome graph”, PLoS Computational Biology 16 (2020),
e1007732, Materials and Methods, “Modeling the P/A matrix via a multivariate Bernoulli
Mixture Model”, “Partitioning of the P/A matrix”, and “Selection of the optimal number
of partitions (K)”. For the M-step in success-probability coordinates see also
C. M. Bishop, *Pattern Recognition and Machine Learning*, §9.3.3.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.GenePresenceAbsenceMixture

open ProbabilityTheory
open Domains.Biology.Omics.PartitionedPangenome
open Cslib.MachineLearning.LatentVariable.ExpectationMaximization (marginal posterior)

variable {N K F : ℕ}

/-! ## Finite sums of pattern probabilities -/

/-- For any binary centroid on `Fin N` and any real dispersions, the centroid–dispersion
product weights sum to one over all binary patterns, without a sign assumption.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (component product). Its algebraic normalization for arbitrary real
dispersions is derived here. -/
theorem sum_component (μ : Fin N → Bool) (ε : Fin N → ℝ) :
    ∑ x, centroidBernoulliWeight μ ε x = 1 := by
  classical
  simp_rw [centroidBernoulliWeight_eq_prod_ite]
  rw [← Fintype.prod_sum (f := fun (j : Fin N) (v : Bool) => if v = μ j then 1 - ε j else ε j)]
  refine Finset.prod_eq_one fun j _ => ?_
  cases μ j <;> simp

/-- For any binary centroid and pattern on `Fin N`, the component product is nonnegative
if all dispersions belong to `[0,1]`.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (component product). The sign bound on the full unit interval is
derived here. -/
theorem component_nonneg (μ : Fin N → Bool) {ε : Fin N → ℝ}
    (hε : ∀ j, ε j ∈ Set.Icc 0 1) (x : Fin N → Bool) : 0 ≤ centroidBernoulliWeight μ ε x := by
  rw [centroidBernoulliWeight_eq_prod_ite]
  refine Finset.prod_nonneg fun j _ => ?_
  split_ifs
  · exact sub_nonneg.mpr (hε j).2
  · exact (hε j).1

/-- For nonnegative mixing weights on `Fin K`, binary centroids on `Fin N`, and dispersions
in `[0,1]`, the mixture weight of each binary pattern is nonnegative.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (mixture formula). Nonnegativity without normalization of the mixing
weights is derived here. -/
theorem mixture_nonneg {π : Fin K → ℝ} (hπ : ∀ k, 0 ≤ π k) (μ : Fin K → Fin N → Bool)
    {ε : Fin K → Fin N → ℝ} (hε : ∀ k j, ε k j ∈ Set.Icc 0 1) (x : Fin N → Bool) :
    0 ≤ ∑ k, π k * centroidBernoulliWeight (μ k) (ε k) x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hπ k) (component_nonneg (μ k) (hε k) x)

/-- For `K` binary centroids on `Fin N`, real dispersions, and real mixing weights summing
to one, the mixture weights sum to one over all binary patterns.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (mixture formula). The normalization identity for real weights and
dispersions is derived here. -/
theorem sum_mixture (π : Fin K → ℝ) (hπ : ∑ k, π k = 1) (μ : Fin K → Fin N → Bool)
    (ε : Fin K → Fin N → ℝ) : (∑ x, ∑ k, π k * centroidBernoulliWeight (μ k) (ε k) x) = 1 := by
  rw [Finset.sum_comm]
  simpa only [← Finset.mul_sum, sum_component, mul_one] using hπ

/-- With dispersions in `[0,1/2]` on `Fin N`, a binary pattern has the same component weight
as its centroid precisely when every coordinate where they differ has dispersion `1/2`.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (centroid as a most probable pattern). The characterization of all ties
is derived here. -/
theorem component_eq_mode_iff (μ x : Fin N → Bool) {ε : Fin N → ℝ}
    (hε : ∀ j, ε j ∈ Set.Icc 0 (1 / 2)) :
    centroidBernoulliWeight μ ε x = centroidBernoulliWeight μ ε μ ↔
      ∀ j, x j ≠ μ j → ε j = 1 / 2 := by
  classical
  let a := fun j => if x j = μ j then 1 - ε j else ε j
  let b := fun j => 1 - ε j
  have hb (j) : 0 < b j := by dsimp [b]; linarith [(hε j).2]
  have ha (j) : 0 ≤ a j := by
    dsimp [a]; split_ifs <;> first | exact (hb j).le | exact (hε j).1
  have hab (j) : a j ≤ b j := by
    dsimp [a, b]; split_ifs <;> linarith [(hε j).2]
  simp only [centroidBernoulliWeight_eq_prod_ite, ↓reduceIte]
  change (∏ j, a j) = (∏ j, b j) ↔ _
  constructor
  · intro heq j hx
    by_contra hne
    have hj : a j < b j := by
      simp [a, b, hx]
      linarith [lt_of_le_of_ne (hε j).2 hne]
    have hrest : ∏ i ∈ Finset.univ.erase j, a i ≤ ∏ i ∈ Finset.univ.erase j, b i :=
      Finset.prod_le_prod₀ (fun i _ => ha i) (fun i _ => hab i)
    have hlt : (∏ i, a i) < ∏ i, b i := by
      rw [← Finset.mul_prod_erase _ a (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ b (Finset.mem_univ j)]
      exact (mul_le_mul_of_nonneg_left hrest (ha j)).trans_lt
        (mul_lt_mul_of_pos_right hj (Finset.prod_pos fun i _ => hb i))
    exact hlt.ne heq
  · intro h
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hx : x j = μ j
    · simp [a, b, hx]
    · norm_num [a, b, hx, h j hx]

/-! ## Triangular initialization and labels -/

private theorem ceil_half (K : ℕ) : ⌈(K : ℝ) / 2⌉₊ = (K + 1) / 2 := by
  apply Nat.le_antisymm
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast (show K ≤ (K + 1) / 2 * 2 by omega)
  · by_contra! h
    have hn : 2 * ⌈(K : ℝ) / 2⌉₊ < K := by omega
    have hr : (2 : ℝ) * (⌈(K : ℝ) / 2⌉₊ : ℝ) < K := by exact_mod_cast hn
    linarith [Nat.le_ceil ((K : ℝ) / 2)]

/-- For any component `k : Fin K` (zero-based), the triangular start at that component
has dispersion `min (k+1) (K-k) / ⌈K/2⌉`, with the quotient taken in the reals.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (piecewise triangular initialization). The minimum formula in
zero-based indices is derived here. -/
theorem initDispersion_eq_height (k : Fin K) :
    initDispersion K k = ((min (k.val + 1) (K - k.val) : ℕ) : ℝ) / (((K + 1) / 2 : ℕ) : ℝ) := by
  have hk := k.isLt
  unfold initDispersion initStep
  rw [ceil_half]
  split_ifs with h
  · have hn : k.val + 1 ≤ K - k.val := by
      have h' : (k.val + 1) * 2 ≤ K := by
        exact_mod_cast (show ((k.val : ℝ) + 1) * 2 ≤ K by linarith)
      omega
    rw [min_eq_left hn, Nat.cast_add, Nat.cast_one, one_div_mul_eq_div]
  · have hn : K - k.val ≤ k.val + 1 := by
      have h' : K < (k.val + 1) * 2 := by
        exact_mod_cast (show (K : ℝ) < ((k.val : ℝ) + 1) * 2 by linarith)
      omega
    rw [min_eq_right hn, Nat.cast_sub hk.le, one_div_mul_eq_div]
    congr 1
    ring

/-- For any component count `K` and real `r`, some triangular starting dispersion is `r`
exactly when `r = m / ⌈K/2⌉` for an integer `m` from `1` through `⌈K/2⌉`.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (triangular initialization). The exact set of attained dispersions is
derived here. -/
theorem mem_range_initDispersion_iff (r : ℝ) :
    r ∈ Set.range (initDispersion K) ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ (K + 1) / 2 ∧
      r = (m : ℝ) / (((K + 1) / 2 : ℕ) : ℝ) := by
  constructor
  · rintro ⟨k, rfl⟩
    have hk := k.isLt
    exact ⟨min (k.val + 1) (K - k.val), by omega, by omega, initDispersion_eq_height k⟩
  · rintro ⟨m, hm, hmax, rfl⟩
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    rw [initDispersion_eq_height]
    have heq : min (m - 1 + 1) (K - (m - 1)) = m := by omega
    rw [Fin.val_mk, heq]

/-- For `k : Fin K`, the initial dispersion is one exactly at the middle component for
odd `K`, or at either middle component for even `K`: in zero-based indices, `k = K/2`
or `k+1 = (K+1)/2`, with natural number divisions.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (triangular initialization). The odd and even peak indices are derived
here. -/
theorem initDispersion_eq_one_iff (k : Fin K) :
    initDispersion K k = 1 ↔ k.val = K / 2 ∨ k.val + 1 = (K + 1) / 2 := by
  have hk := k.isLt
  have hn : 0 < (K + 1) / 2 := by omega
  have hd : ((((K + 1) / 2 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast hn.ne'
  rw [initDispersion_eq_height, div_eq_one_iff_eq hd, Nat.cast_inj]
  omega

/-- For `K ≥ 3` the triangular initial weights are positive and sum to one, and every
initial dispersion lies in `(0,1]`. No upper bound of `1/2` is imposed on this start.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (uniform weights and triangular dispersions). The bounds for the stated
starting values are derived here. -/
theorem triangularStart (hK : 3 ≤ K) :
    (∀ k, 0 < initWeight K k) ∧ (∑ k, initWeight K k = 1) ∧
      ∀ k, initDispersion K k ∈ Set.Ioc 0 1 := by
  have h : 0 < K := by omega
  exact ⟨fun _ => one_div_pos.mpr (by exact_mod_cast h), sum_initWeight h,
    fun k => ⟨initDispersion_pos h k, initDispersion_le_one h k⟩⟩

/-- For a zero-based index `k : Fin K`, label the first component persistent, the last
nonfirst component cloud, and all remaining components shell, independently of the centroid.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (partition labels by position for `K ≥ 3`). First-position priority for
`K = 1` is a convention of this definition. -/
def positionClass (k : Fin K) : PartitionClass :=
  if k.val = 0 then .persistent else if k.val + 1 = K then .cloud else .shell

/-- For `k : Fin K`, its position label is shell exactly when it is strictly between
the first and last components.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (positional shell class). The zero-based equivalence for arbitrary `K`
is derived here. -/
theorem positionClass_eq_shell_iff (k : Fin K) :
    positionClass k = .shell ↔ 0 < k.val ∧ k.val + 1 < K := by
  have hk := k.isLt
  unfold positionClass
  split_ifs <;> simp_all
  omega

/-- For real membership scores `t` on `Fin K`, give the position label of the partition
selected by `assign t`, or the shell label if no score exceeds one half.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Partitioning of the P/A matrix” (posterior
threshold and shell fallback); “Modeling the P/A matrix via a multivariate Bernoulli Mixture
Model” (position labels). For arbitrary scores with several entries above one half, `assign`
chooses one of them. -/
noncomputable def assignedPositionClass (t : Fin K → ℝ) : PartitionClass :=
  (assign t).elim .shell positionClass

/-- For nonnegative membership scores on `Fin K` summing to one, if the score of `k`
strictly exceeds one half then the family receives the position label of `k`.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Partitioning of the P/A matrix” (posterior
assignment) and its positional partition labels. The implication for normalized scores is
derived here. -/
theorem assignedPositionClass_of_majority {t : Fin K → ℝ} (ht : ∀ k, 0 ≤ t k)
    (hs : ∑ k, t k = 1) {k : Fin K} (hk : 1 / 2 < t k) :
    assignedPositionClass t = positionClass k := by
  simp [assignedPositionClass, (assign_eq_some_iff ht hs k).2 hk]

/-- If every membership score on `Fin K` is at most one half, the family is assigned to shell.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Partitioning of the P/A matrix” (shell fallback).
The formulation for arbitrary scores bounded above by one half is derived here. -/
theorem assignedPositionClass_of_no_majority {t : Fin K → ℝ} (ht : ∀ k, t k ≤ 1 / 2) :
    assignedPositionClass t = .shell := by
  simp [assignedPositionClass, (assign_eq_none_iff t).2 ht]

/-! ## The centroid–dispersion M-step -/

/-- For real responsibilities `w` on `F` families, a binary genome column `x`, and a
candidate centroid bit `b`, sum the weights of the families whose bits differ from `b`.

Source: Bishop, *Pattern Recognition and Machine Learning*, §9.3.3 (responsibility-weighted
binary counts). The mismatch-count notation for either centroid bit is introduced here. -/
noncomputable def mismatch (w : Fin F → ℝ) (x : Fin F → Bool) (b : Bool) : ℝ :=
  ∑ i, if x i = b then 0 else w i

/-- For real responsibilities `w` and a binary column `x` on `F` families, choose the bit
of smaller mismatch weight, breaking ties in favor of presence.

Sources: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (centroid convention); Bishop, *Pattern Recognition and Machine
Learning*, §9.3.3 (Bernoulli update). The weighted comparison is derived here; presence on a tie
is a convention. -/
noncomputable def updatedCentroid (w : Fin F → ℝ) (x : Fin F → Bool) : Bool :=
  decide (mismatch w x true ≤ mismatch w x false)

/-- For real responsibilities `w` and a binary column `x` on `F` families, divide the
mismatch weight at the updated centroid by the total weight, with zero denominator read as zero.

Sources: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (dispersion as a mismatch probability); Bishop, *Pattern Recognition
and Machine Learning*, §9.3.3 (weighted Bernoulli update). Its centroid-coordinate form is
derived here; zero on zero total is a convention. -/
noncomputable def updatedDispersion (w : Fin F → ℝ) (x : Fin F → Bool) : ℝ :=
  mismatch w x (updatedCentroid w x) / ∑ i, w i

/-- For real responsibilities `w` on `F` families and a binary column `x`, the mismatch
weights of the two candidate bits add up to the total weight.

Source: Bishop, *Pattern Recognition and Machine Learning*, §9.3.3 (weighted binary counts).
Their decomposition of the total weight for arbitrary real weights is derived here. -/
theorem mismatch_add (w : Fin F → ℝ) (x : Fin F → Bool) :
    mismatch w x true + mismatch w x false = ∑ i, w i := by
  rw [mismatch, mismatch, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> simp

/-- For real responsibilities `w` on `F` families and a binary column `x`, the updated
centroid has no greater mismatch weight than either candidate bit `b`.

Sources: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (binary centroid); Bishop, *Pattern Recognition and Machine Learning*,
§9.3.3 (weighted binary counts). The minimum-mismatch inequality is derived here. -/
theorem updatedCentroid_minimizes (w : Fin F → ℝ) (x : Fin F → Bool) (b : Bool) :
    mismatch w x (updatedCentroid w x) ≤ mismatch w x b := by
  by_cases h : mismatch w x true ≤ mismatch w x false
  · cases b <;> simp [updatedCentroid, h]
  · cases b <;> simp [updatedCentroid, h, le_of_not_ge h]

/-- For nonnegative responsibilities `w` on `F` families with positive total and a binary
column `x`, the updated dispersion belongs to `[0,1/2]` and its implied presence probability
is the responsibility-weighted fraction of present families.

Sources: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (centroid–dispersion coordinates); Bishop, *Pattern Recognition and
Machine Learning*, §9.3.3 (weighted success frequency). The dispersion bound and recovery
identity are derived here. -/
theorem updatedDispersion_spec {w : Fin F → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : 0 < ∑ i, w i)
    (x : Fin F → Bool) :
    updatedDispersion w x ∈ Set.Icc 0 (1 / 2) ∧
      (if updatedCentroid w x then 1 - updatedDispersion w x else updatedDispersion w x) =
        mismatch w x false / ∑ i, w i := by
  have hn (b : Bool) : 0 ≤ mismatch w x b :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact le_rfl | exact hw i
  have ht := updatedCentroid_minimizes w x true
  have hf := updatedCentroid_minimizes w x false
  have hadd := mismatch_add w x
  refine ⟨⟨div_nonneg (hn _) hs.le, (div_le_iff₀ hs).mpr (by linarith)⟩, ?_⟩
  cases h : updatedCentroid w x <;> simp only [updatedDispersion, h, Bool.false_eq_true,
    ↓reduceIte]
  apply (eq_div_iff hs.ne').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hs.ne']
  linarith

/-- For a binary `F`-by-`N` matrix and real responsibilities for one component, its shared
updated dispersion pools mismatches to the columnwise weighted-majority centroid and divides
by `N` times the total weight. A zero denominator gives zero.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (shared dispersion within a partition). The pooled mismatch update is
derived here; zero on a zero denominator is a convention. -/
noncomputable def updatedSharedDispersion (w : Fin F → ℝ) (X : Fin F → Fin N → Bool) : ℝ :=
  (∑ j, let x := fun i => X i j; mismatch w x (updatedCentroid w x)) / (N * ∑ i, w i)

/-- For a binary `F`-by-`N` matrix and real responsibilities for one component, the pooled
shared dispersion equals the mean of the `N` columnwise updated dispersions, with division
by zero interpreted as zero.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (shared dispersion within a partition). The identity between the pooled
update and the columnwise mean is derived here. -/
theorem updatedSharedDispersion_eq_mean (w : Fin F → ℝ) (X : Fin F → Fin N → Bool) :
    updatedSharedDispersion w X = (∑ j, updatedDispersion w (fun i => X i j)) / N := by
  simp only [updatedSharedDispersion, updatedDispersion, ← Finset.sum_div, div_div, mul_comm]

/-- For a binary matrix with `N > 0` columns and nonnegative responsibilities of positive
total, the shared updated dispersion belongs to `[0,1/2]`.

Source: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (shared dispersion within a partition). The bound for the pooled update
is derived here. -/
theorem updatedSharedDispersion_mem {w : Fin F → ℝ} (hN : 0 < N) (hw : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) (X : Fin F → Fin N → Bool) :
    updatedSharedDispersion w X ∈ Set.Icc 0 (1 / 2) := by
  rw [updatedSharedDispersion_eq_mean]
  have h (j : Fin N) := (updatedDispersion_spec hw hs (fun i => X i j)).1
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (h j).1) (Nat.cast_nonneg _), ?_⟩
  apply (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
  calc ∑ j, updatedDispersion w (fun i => X i j) ≤ ∑ _ : Fin N, (1 / 2 : ℝ) :=
         Finset.sum_le_sum fun j _ => (h j).2
       _ = _ := by simp [mul_comm]

/-- For `F` families and `K` components, the updated weight of `k` is the mean of its
real responsibilities `t i k`; if `F = 0` the quotient is read as zero.

Source: Bishop, *Pattern Recognition and Machine Learning*, §9.3.3 (the mixing-proportion update
for a Bernoulli mixture). The zero-family value is a convention of this definition. -/
noncomputable def updatedWeight (t : Fin F → Fin K → ℝ) (k : Fin K) : ℝ :=
  (∑ i, t i k) / F

/-- With `F > 0` and nonnegative responsibilities whose `K` entries sum to one in every
row, all updated weights are nonnegative and the sum of the updated weights is one.

Source: Bishop, *Pattern Recognition and Machine Learning*, §9.3.3 (the mixing-proportion
update). Nonnegativity and normalization for row-stochastic responsibilities are derived here. -/
theorem updatedWeight_simplex {t : Fin F → Fin K → ℝ} (hF : 0 < F)
    (ht : ∀ i k, 0 ≤ t i k) (hs : ∀ i, ∑ k, t i k = 1) :
    (∀ k, 0 ≤ updatedWeight t k) ∧ ∑ k, updatedWeight t k = 1 := by
  refine ⟨fun k => div_nonneg (Finset.sum_nonneg fun i _ => ht i k) (Nat.cast_nonneg _), ?_⟩
  simp only [updatedWeight, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp [hs, (show (F : ℝ) ≠ 0 by exact_mod_cast hF.ne')]

open Cslib.MachineLearning.LatentVariable.BernoulliMixture (ValidParams resp mStep ones mass)

/-- For a product Bernoulli mixture with positive mixing weights summing to one and success
probabilities strictly between zero and one, let `t` be its E-step on an `F`-by-`N` binary
matrix. For a component of positive total responsibility, its mean responsibility equals its
usual M-step weight, even if `N = 0`. For every genome, the updated centroid and dispersion
encode the usual M-step success probability.

Sources: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (centroid–dispersion coordinates); Bishop, *Pattern Recognition and
Machine Learning*, §9.3.3 (Bernoulli-mixture M-step). The agreement in these two
parameterizations is derived here. -/
theorem agrees_with_bernoulli_mStep (θ : ValidParams N K) (X : Fin F → Fin N → Bool) (k : Fin K)
    (hk : 0 < mass X θ k) :
    let t := fun i => resp θ (X i)
    let w := fun i => t i k
    updatedWeight t k = (mStep X θ).weight k ∧
      ∀ j : Fin N,
        let x := fun i => X i j
        (if updatedCentroid w x then 1 - updatedDispersion w x else updatedDispersion w x) =
          (mStep X θ).prob k j := by
  dsimp only
  refine ⟨rfl, fun j => ?_⟩
  refine (updatedDispersion_spec
    (fun i => (Cslib.MachineLearning.LatentVariable.BernoulliMixture.resp_pos θ (X i) k).le)
    hk (fun i => X i j)).2.trans ?_
  change mismatch _ _ false / _ = ones X θ k j / _
  congr 1
  exact Finset.sum_congr rfl fun i _ => by cases h : X i j <;> simp [h]

/-- Given parameters with at least three components, probability mixing weights, and
coordinate dispersions in `[0,1/2]`, `F > 0` families with nonzero row probabilities give
E-step posteriors whose M-step weights sum to one and are nonnegative. In every component
of positive total responsibility, each updated dispersion lies in `[0,1/2]`, and the fitted
presence probability is the weighted fraction of families present in that genome.

Sources: Gautreau et al., “PPanGGOLiN” (2020), “Modeling the P/A matrix via a multivariate
Bernoulli Mixture Model” (mixture parameters) and “Partitioning of the P/A matrix” (posterior
memberships); Bishop, *Pattern Recognition and Machine Learning*, §9.3.3 (Bernoulli EM updates).
The bounds and recovery identity for this posterior update are derived here. -/
theorem posterior_mStep (θ : Params K (Fin N)) (X : Fin F → Fin N → Bool) (hF : 0 < F)
    (hX : ∀ i, marginal joint θ (X i) ≠ 0) :
    let t := fun i => posterior joint θ (X i)
    (∀ k, 0 ≤ updatedWeight t k) ∧ (∑ k, updatedWeight t k = 1) ∧
      ∀ k, let w := fun i => t i k
           0 < ∑ i, w i → ∀ j, let x := fun i => X i j
             updatedDispersion w x ∈ Set.Icc 0 (1 / 2) ∧
               (if updatedCentroid w x then 1 - updatedDispersion w x else updatedDispersion w x) =
                 mismatch w x false / ∑ i, w i := by
  dsimp only
  obtain ⟨hn, hs⟩ := updatedWeight_simplex hF (fun i k => posterior_nonneg θ (X i) k)
    (fun i => sum_posterior θ (X i) (hX i))
  exact ⟨hn, hs, fun k hk j => updatedDispersion_spec (fun i => posterior_nonneg θ (X i) k) hk _⟩

end Domains.Biology.Bioinformatics.GenePresenceAbsenceMixture
