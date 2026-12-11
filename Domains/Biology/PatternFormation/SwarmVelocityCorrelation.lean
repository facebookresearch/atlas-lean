/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Prod
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Connected velocity correlations in a finite swarm

Attanasi et al., *Collective behaviour without collective order in wild swarms of midges*,
PLoS Comput. Biol. 10 (2014), e1003697, https://doi.org/10.1371/journal.pcbi.1003697.
Their two frames are one time step apart in real Euclidean three-space. The finite sums
below work in any real inner product space. `IsCollectiveFit` specifies the two successive
least-squares fits; the centering identity does not require optimality or uniqueness.

The radial and cumulative correlations both omit the diagonal. At positive mean square, the
mean **diagonal** self-correlation is one; the first radial bin need not be. If the residuals
also sum to zero, the cumulative correlation is **minus one** at and beyond the diameter
(Supporting Information, §2, Eq. (9)). For a sampled positive-to-nonpositive crossing we use
the first nonpositive sample after a positive one, without interpolation. Empty bins do not
count; a later exact zero does not supersede an earlier sign change.
-/

@[expose] public section

namespace SwarmVelocityCorrelation

open Finset
open scoped InnerProductSpace

noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For finitely many positions `x`, the centered position of `i` is its position minus
`(1/N) ∑ⱼ xⱼ`, where `N` is the number of animals.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Methods, before Eq. (5). -/
def centered (x : ι → E) (i : ι) : E :=
  x i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, x j

/-- For two finite frames one time unit apart, orthogonal map `R` and real dilatation `a`,
the residual is the later centered position minus `a` times the rotated earlier centered
position. The empirical choice of `R` and `a` is specified by `IsCollectiveFit`.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Methods, Eqs. (5)–(7). -/
def fluctuation (x y : ι → E) (R : E ≃ₗᵢ[ℝ] E) (a : ℝ) (i : ι) : E :=
  centered y i - a • R (centered x i)

/-- For two finite frames one time unit apart, a collective fit requires finite-dimensional
real space and a proper rotation `R` (orthogonal, determinant `+1`). At scale one, `R`
minimizes the squared residual loss over **proper rotations**. Holding `R` fixed, the real
scale `a` minimizes that loss over real scales. Neither optimizer need be unique.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Methods, Eqs. (6)–(7);
W. Kabsch, “A discussion of the solution for the best rotation to relate two sets of vectors”,
Acta Cryst. A34 (1978), 827–828. -/
def IsCollectiveFit (x y : ι → E) (R : E ≃ₗᵢ[ℝ] E) (a : ℝ) : Prop :=
  FiniteDimensional ℝ E ∧ R.toLinearEquiv.toLinearMap.det = 1 ∧
  (∀ S : E ≃ₗᵢ[ℝ] E, S.toLinearEquiv.toLinearMap.det = 1 →
    ∑ i, ‖fluctuation x y R 1 i‖ ^ 2 ≤ ∑ i, ‖fluctuation x y S 1 i‖ ^ 2) ∧
  ∀ b : ℝ, ∑ i, ‖fluctuation x y R a i‖ ^ 2 ≤ ∑ i, ‖fluctuation x y R b i‖ ^ 2

private theorem sum_centered [Nonempty ι] (x : ι → E) : ∑ i, centered x i = 0 := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [centered, sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn]

/-- For two nonempty finite frames and any orthogonal map and real scale, the residuals
sum to zero, including when the fit is degenerate or not unique.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eq. (7), Text S1 §2; derived here. -/
theorem sum_fluctuation [Nonempty ι] (x y : ι → E) (R : E ≃ₗᵢ[ℝ] E) (a : ℝ) :
    ∑ i, fluctuation x y R a i = 0 := by
  simp [fluctuation, sum_sub_distrib, ← Finset.smul_sum, ← map_sum, sum_centered]

private theorem centered_rigid [Nonempty ι] (x : ι → E) (T : E ≃ₗᵢ[ℝ] E) (b : E) (i : ι) :
    centered (fun j => T (x j) + b) i = T (centered x i) := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [centered, sum_add_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, hn,
    map_sub, map_smul, map_sum]

/-- For two nonempty finite frames, independent translations of the frames leave the
residual unchanged, and a common orthogonal change of coordinates `T` rotates it by `T`,
when the fitted orthogonal map is conjugated by `T` and the real scale stays fixed.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eq. (7); derived here. -/
theorem fluctuation_rigid [Nonempty ι] (x y : ι → E) (R T : E ≃ₗᵢ[ℝ] E) (a : ℝ)
    (b c : E) (i : ι) :
    fluctuation (fun j => T (x j) + b) (fun j => T (y j) + c) (T.symm.trans (R.trans T)) a i =
      T (fluctuation x y R a i) := by
  simp [fluctuation, centered_rigid, map_sub, map_smul]

/-- For finite residuals `v`, their mean square is `∑ᵢ ⟪vᵢ,vᵢ⟫ / N`; empty means are
extended by zero.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eq. (1). -/
def meanSquare (v : ι → E) : ℝ := (∑ i, ⟪v i, v i⟫_ℝ) / Fintype.card ι

/-- For finite residuals `v`, the dimensionless fluctuation is `vᵢ / √(meanSquare v)`.
It is extended by zero if the RMS vanishes.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eq. (1). -/
def dimensionless (v : ι → E) (i : ι) : E := (Real.sqrt (meanSquare v))⁻¹ • v i

/-- For finite residuals of positive mean square, the inner product of two dimensionless
fluctuations is the raw inner product divided by the mean square.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eqs. (1)–(2); derived here. -/
theorem inner_dimensionless (v : ι → E) (hv : 0 < meanSquare v) (i j : ι) :
    ⟪dimensionless v i, dimensionless v j⟫_ℝ = ⟪v i, v j⟫_ℝ / meanSquare v := by
  simp only [dimensionless, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← mul_inv_rev, Real.mul_self_sqrt hv.le, div_eq_inv_mul]

/-- For finite residuals of positive mean square, the mean diagonal self-correlation
of their dimensionless fluctuations is exactly one. This does not concern distinct pairs.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eq. (1) and Methods,
“Normalization of the correlation function”; identity derived here. -/
theorem self_correlation_eq_one (v : ι → E) (hv : 0 < meanSquare v) :
    meanSquare (dimensionless v) = 1 := by
  have hscale (c : ℝ) : meanSquare (fun i => c • v i) = (c * c) * meanSquare v := by
    simp only [meanSquare, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      ← Finset.mul_sum, mul_div_assoc]
  change meanSquare (fun i => (Real.sqrt (meanSquare v))⁻¹ • v i) = 1
  rw [hscale, ← mul_inv_rev, Real.mul_self_sqrt hv.le, inv_mul_cancel₀ hv.ne']

/-- For two nonempty finite frames, any orthogonal map and real dilatation, the sum over
all ordered pairs of inner products of the **unscaled** fitted-motion residuals is zero.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eq. (7), Text S1 §2; derived here. -/
theorem fluctuation_all_pairs_sum [Nonempty ι] (x y : ι → E) (R : E ≃ₗᵢ[ℝ] E) (a : ℝ) :
    ∑ i, ∑ j, ⟪fluctuation x y R a i, fluctuation x y R a j⟫_ℝ = 0 := by
  simp_rw [← inner_sum, sum_fluctuation, inner_zero_right, Finset.sum_const_zero]

/-- For any finite zero-sum residuals (including the zero family), the sum over **all**
ordered pairs of inner products of dimensionless fluctuations is zero.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Text S1 §2, before Eq. (9);
derived here. -/
theorem all_pairs_sum_eq_zero (v : ι → E) (hv : ∑ i, v i = 0) :
    ∑ i, ∑ j, ⟪dimensionless v i, dimensionless v j⟫_ℝ = 0 := by
  have h : ∑ j, dimensionless v j = 0 := by simp [dimensionless, ← Finset.smul_sum, hv]
  simp_rw [← inner_sum, h, inner_zero_right, Finset.sum_const_zero]

/-- For finite positions `x` and a set of distances `B`, the ordered pairs `(i,j)` in
that distance band satisfy `i ≠ j` and `dist (x i) (x j) ∈ B`.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eqs. (2)–(3). -/
def radialPairs {P : Type*} [PseudoMetricSpace P] (x : ι → P) (B : Set ℝ) : Finset (ι × ι) :=
  open Classical in (univ : Finset ι).offDiag.filter fun p => dist (x p.1) (x p.2) ∈ B

/-- For finite positions and residuals, `C(r)` averages the inner products of dimensionless
fluctuations over ordered distinct pairs with `r < rᵢⱼ < r + dr`. A bin with no pairs
(in particular for nonpositive width), or data with zero RMS, has no measured value.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eqs. (1)–(2). -/
def connectedCorrelation {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E)
    (r dr : ℝ) : Option ℝ := by
  classical
  let pairs := radialPairs x (Set.Ioo r (r + dr))
  exact if 0 < meanSquare v ∧ pairs.Nonempty then
    some ((∑ p ∈ pairs, ⟪dimensionless v p.1, dimensionless v p.2⟫_ℝ) / pairs.card)
  else none

/-- For finite positions and residuals, `Q(r)` sums the dimensionless inner products over
ordered distinct pairs with `rᵢⱼ ≤ r`, and divides by the number of animals, not the
number of pairs. Empty or zero-RMS data are extended by zero.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eqs. (1), (3). -/
def cumulativeCorrelation {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E)
    (r : ℝ) : ℝ :=
  (∑ p ∈ radialPairs x (Set.Iic r), ⟪dimensionless v p.1, dimensionless v p.2⟫_ℝ) /
    Fintype.card ι

/-- For finite positions and residuals, `r₀` is the least nonnegative sampled radius at
which a populated bin of width `dr` has correlation **exactly zero** at positive RMS.
An earlier change from positive to negative may occur without such an exact bin.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eq. (2), Fig. 3;
exact-equality diagnostic distinguished here from a sampled zero-crossing. -/
def IsFirstZeroBin {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E)
    (samples : Set ℝ) (dr r₀ : ℝ) : Prop :=
  IsLeast {r | r ∈ samples ∧ 0 ≤ r ∧ connectedCorrelation x v r dr = some 0} r₀

/-- For finite positions and residuals, measure `C` in width-`dr` bins at nonnegative
sampled radii. The first downward zero-crossing is recorded at the **least** sampled
radius with measured `C ≤ 0` after some strictly earlier sampled radius with measured
`C > 0`. Both bins must be populated and have positive RMS. This uses the right sample,
not interpolation, ignores missing values, and requires no exactly zero bin or existence.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Results, “Correlation”
after Eq. (2) and Fig. 3; the right-sample discretization is specified here. -/
def IsCorrelationLength {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E)
    (samples : Set ℝ) (dr r₀ : ℝ) : Prop :=
  IsLeast {r | r ∈ samples ∧ (∃ c ≤ 0, connectedCorrelation x v r dr = some c) ∧
    ∃ s ∈ samples, 0 ≤ s ∧ s < r ∧ ∃ c > 0, connectedCorrelation x v s dr = some c} r₀

/-- Given finite positions and residuals, take the first populated nonpositive bin after a
populated positive bin on the nonnegative sampled radii, at the specified width and positive
RMS. The susceptibility is `Q(r₀)` at this right-hand sample of the first crossing.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Fig. 3, Text S1 §2, Eq. (10);
right-sample discretization as in `IsCorrelationLength`. -/
def susceptibility {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E)
    {samples : Set ℝ} {dr : ℝ} (r₀ : {r // IsCorrelationLength x v samples dr r}) : ℝ :=
  cumulativeCorrelation x v r₀.val

/-- In a nonempty finite swarm with zero-sum residuals of positive mean square,
whenever every pair distance is at most `r`, the distinct-pair cumulative correlation
is `−1`: deleting the diagonal subtracts its normalized contribution of one.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Text S1 §2, Eq. (9). -/
theorem cumulative_eq_neg_one_of_all_dist_le {P : Type*} [PseudoMetricSpace P]
    (x : ι → P) (v : ι → E) (hzero : ∑ i, v i = 0) (hv : 0 < meanSquare v) (r : ℝ)
    (hr : ∀ i j, dist (x i) (x j) ≤ r) : cumulativeCorrelation x v r = -1 := by
  classical
  let s : Finset ι := univ
  let w (p : ι × ι) := ⟪dimensionless v p.1, dimensionless v p.2⟫_ℝ
  have hd : (∑ p ∈ s.diag, w p) / Fintype.card ι = 1 := by
    simpa [s, w, Finset.diag, Function.diag, meanSquare] using self_correlation_eq_one v hv
  have ha : (∑ p ∈ s.diag, w p) + (∑ p ∈ s.offDiag, w p) = 0 := by
    rw [← Finset.sum_union s.disjoint_diag_offDiag, s.diag_union_offDiag, Finset.sum_product]
    exact all_pairs_sum_eq_zero v hzero
  have hp : radialPairs x (Set.Iic r) = s.offDiag := by ext p; simp [radialPairs, s, hr]
  unfold cumulativeCorrelation
  rw [hp]
  change (∑ p ∈ s.offDiag, w p) / Fintype.card ι = -1
  rw [show (∑ p ∈ s.offDiag, w p) = -(∑ p ∈ s.diag, w p) by linarith, neg_div, hd]

/-- For finite positions and residuals, the shell weight at `s` is the sum of the
normalized inner products of all ordered distinct pairs separated by **exactly** `s`.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Text S1 §2, Eq. (6);
finite-shell grouping of Eq. (3), derived here. -/
def shellWeight {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E) (s : ℝ) : ℝ :=
  ∑ p ∈ radialPairs x {s}, ⟪dimensionless v p.1, dimensionless v p.2⟫_ℝ

private theorem cumulative_by_shell {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E)
    (r : ℝ) : cumulativeCorrelation x v r =
    (∑ s ∈ (univ : Finset ι).offDiag.image (fun p => dist (x p.1) (x p.2)),
      if s ≤ r then shellWeight x v s else 0) / Fintype.card ι := by
  classical
  let pairs := (univ : Finset ι).offDiag
  let d (p : ι × ι) := dist (x p.1) (x p.2)
  let w (p : ι × ι) := ⟪dimensionless v p.1, dimensionless v p.2⟫_ℝ
  let radii := (pairs.image d).filter (· ≤ r)
  have h := Finset.sum_fiberwise_eq_sum_filter pairs radii d w
  have hp : (pairs.filter fun p => d p ∈ radii) = radialPairs x (Set.Iic r) := by
    ext p
    simp only [radii, radialPairs, mem_filter, Set.mem_Iic]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_image_of_mem d h.1, h.2⟩⟩
  rw [cumulativeCorrelation, ← hp, ← h]
  congr 1
  exact Finset.sum_filter (· ≤ r) (shellWeight x v)

/-- For finite positions and residuals at positive RMS, let `r₀` be the first nonpositive
populated sample of `C` after a positive one on the nonnegative sampling grid, with the
specified bin width. Suppose every exact-distance shell through `r₀` has nonnegative total
weight and every later shell has nonpositive total weight. Then `χ = Q(r₀)` is nonnegative
and dominates `Q(r)` at every real cutoff. A sign change between binned averages alone
does not imply these shell signs or uniqueness of the peak.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Fig. 3, Text S1 §2,
Eqs. (6), (10); finite-shell sufficient conditions derived here. -/
theorem susceptibility_peak {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E)
    {samples : Set ℝ} {dr : ℝ} (r₀ : {r // IsCorrelationLength x v samples dr r})
    (hpos : ∀ s ≤ r₀.val, 0 ≤ shellWeight x v s)
    (hneg : ∀ s > r₀.val, shellWeight x v s ≤ 0) :
    0 ≤ susceptibility x v r₀ ∧ ∀ r, cumulativeCorrelation x v r ≤ susceptibility x v r₀ := by
  unfold susceptibility
  simp_rw [cumulative_by_shell]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun s _ => by
      split_ifs with h
      · exact hpos s h
      · exact le_rfl) (Nat.cast_nonneg _)
  · intro r
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro s _
    by_cases h : s ≤ r₀.val
    · split_ifs <;> simp_all [hpos s h]
    · split_ifs <;> simp_all [hneg s (lt_of_not_ge h)]

/-- For finite positions and residuals, let `r₀` be the first nonpositive populated sample
after a positive one on the nonnegative sampled radii at the specified width and positive
RMS. Suppose the total weight of every exact shell is nonnegative through `r₀` and
nonpositive afterwards. If every
earlier sampled cutoff misses at least one strictly positive shell included at `r₀`, then
`r₀` is the first sampled maximizer of `Q` (later sampled radii may tie).
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Fig. 3, Text S1 §2, Eq. (10);
strictness criterion for sampled cutoffs derived here. -/
theorem susceptibility_first_peak {P : Type*} [PseudoMetricSpace P] (x : ι → P) (v : ι → E)
    {samples : Set ℝ} {dr : ℝ} (r₀ : {r // IsCorrelationLength x v samples dr r})
    (hpos : ∀ s ≤ r₀.val, 0 ≤ shellWeight x v s)
    (hneg : ∀ s > r₀.val, shellWeight x v s ≤ 0)
    (hstrict : ∀ r ∈ samples, r < r₀.val → ∃ i j, i ≠ j ∧ r < dist (x i) (x j) ∧
      dist (x i) (x j) ≤ r₀.val ∧ 0 < shellWeight x v (dist (x i) (x j))) :
    IsLeast {r | r ∈ samples ∧ ∀ t ∈ samples,
      cumulativeCorrelation x v t ≤ cumulativeCorrelation x v r} r₀.val := by
  classical
  have hr₀ := r₀.property.1.1
  refine ⟨⟨hr₀, fun t _ => (susceptibility_peak x v r₀ hpos hneg).2 t⟩, ?_⟩
  intro r hr
  by_contra! hlt
  obtain ⟨i, j, hij, hlo, hhi, hw⟩ := hstrict r hr.1 hlt
  let _ : Nonempty ι := ⟨i⟩
  apply (not_lt_of_ge (hr.2 r₀.val hr₀))
  rw [cumulative_by_shell, cumulative_by_shell]
  apply div_lt_div_of_pos_right _ (Nat.cast_pos.mpr Fintype.card_pos)
  apply Finset.sum_lt_sum
  · intro s _
    by_cases hs : s ≤ r
    · simp [hs, hs.trans hlt.le]
    · by_cases ht : s ≤ r₀.val
      · simpa [hs, ht] using hpos s ht
      · simp [hs, ht]
  · refine ⟨dist (x i) (x j), Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩, ?_⟩
    · simpa using hij
    · simpa [not_le.mpr hlo, hhi] using hw

private theorem dimensionless_rigid (v : ι → E) (T : E ≃ₗᵢ[ℝ] E) (i : ι) :
    dimensionless (fun j => T (v j)) i = T (dimensionless v i) := by
  simp [dimensionless, meanSquare, map_smul]

private theorem radialPairs_rigid (x : ι → E) (T : E ≃ₗᵢ[ℝ] E) (b : E) (B : Set ℝ) :
    radialPairs (fun i => T (x i) + b) B = radialPairs x B := by
  classical
  ext p
  simp [radialPairs, dist_add_right, T.dist_map]

/-- For any finite positions and residuals in the same real inner product space, a common
orthogonal map on both, and a translation of the positions, preserve the connected
correlation in every radial bin, including bins with no measured value.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eqs. (1)–(2); derived here. -/
theorem connectedCorrelation_rigid (x v : ι → E) (T : E ≃ₗᵢ[ℝ] E) (b : E) (r dr : ℝ) :
    connectedCorrelation (fun i => T (x i) + b) (fun i => T (v i)) r dr =
      connectedCorrelation x v r dr := by
  classical
  simp [connectedCorrelation, meanSquare, radialPairs_rigid, dimensionless_rigid, T.inner_map_map]

/-- For any finite positions and residuals in the same real inner product space, a common
orthogonal map on both, and a translation of the positions, preserve the cumulative
correlation at every real cutoff, including pair-distance endpoints.
Sources: Attanasi et al., doi:10.1371/journal.pcbi.1003697, Eqs. (1), (3); derived here. -/
theorem cumulativeCorrelation_rigid (x v : ι → E) (T : E ≃ₗᵢ[ℝ] E) (b : E) (r : ℝ) :
    cumulativeCorrelation (fun i => T (x i) + b) (fun i => T (v i)) r =
      cumulativeCorrelation x v r := by
  simp [cumulativeCorrelation, radialPairs_rigid, dimensionless_rigid, T.inner_map_map]

end

end SwarmVelocityCorrelation
