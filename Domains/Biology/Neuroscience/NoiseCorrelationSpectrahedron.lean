/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.MaximumOnExtremePoints
public import Mathlib.LinearAlgebra.Matrix.PosDef
import MathlibExt.LinearAlgebra.Matrix.MatrixFractionalConvex
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Module
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Order.Star.Real

/-!
# Linear Fisher information and the boundary of allowed noise correlations

Fixing single-neuron variances cuts the positive semidefinite cone by affine constraints.
Linear Fisher information uses an ordinary inverse on the positive definite part. On a smaller
admissible region the boundary is that of the region, not necessarily the singular locus.

* `linearFisherInformation_boundary_optimality` gives extreme-point attainment and the
  intrinsic-boundary alternative on a nonempty compact convex positive definite region.
* `exists_fisher_max_with_saturated_floor` shows that an extreme optimizer saturates the
  spectral floor on the entire fixed-diagonal region when there are at least two neurons.
* `exists_singular_fisher_maximizing_sequence` lets that floor tend to zero without assigning
  Fisher information to the limiting singular covariance.
-/

@[expose] public section

open Matrix Set

namespace PopulationCode

/-- For a finite population and prescribed real marginal variances `v`, the noise-covariance
spectrahedron consists of real positive semidefinite matrices with diagonal `v`. Positive
semidefiniteness includes symmetry. The definition does not require the variances to be positive.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), e1003469,
“Optimal correlations lie on boundaries”. -/
def noiseCovariances {n : ℕ} (v : Fin n → ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | A.PosSemidef ∧ A.diag = v}

/-- For any finite population and any fixed real diagonal `v`, the positive semidefinite noise
covariances with diagonals `v` form a convex set (possibly empty).

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014),
“Optimal correlations lie on boundaries”. -/
theorem convex_noiseCovariances {n : ℕ} (v : Fin n → ℝ) : Convex ℝ (noiseCovariances v) := by
  intro A hA B hB a b ha hb hab
  refine ⟨(hA.1.smul ha).add (hB.1.smul hb), ?_⟩
  funext i
  change a * A.diag i + b * B.diag i = v i
  rw [hA.2, hB.2, ← add_mul, hab, one_mul]

/-- For any finite population and any fixed real diagonal `v`, the positive semidefinite noise
covariances with diagonal `v` form a compact set (possibly empty).

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014),
“Optimal correlations lie on boundaries”; compactness follows from the two-neuron minors. -/
theorem isCompact_noiseCovariances {n : ℕ} (v : Fin n → ℝ) : IsCompact (noiseCovariances v) := by
  let bound (i j : Fin n) := v i * v j + 1
  let box := univ.pi fun i => univ.pi fun j => Icc (-bound i j) (bound i j)
  have hc : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hcl : IsClosed (noiseCovariances v) := IsClosed.inter isClosed_setOfPred_posSemidef
    (isClosed_eq continuous_matrix_diag continuous_const)
  apply hc.of_isClosed_subset hcl
  intro A hA i _ j _
  have hs : A j i = A i j := by simpa using hA.1.isHermitian.apply i j
  have hminor := (hA.1.submatrix ![i, j]).det_nonneg
  have hi : A i i = v i := congrFun hA.2 i
  have hj : A j j = v j := congrFun hA.2 j
  have hsq : 0 ≤ v i * v j - A i j * A i j := by
    simpa [det_fin_two, submatrix, hi, hj, hs] using hminor
  change -(v i * v j + 1) ≤ A i j ∧ A i j ≤ v i * v j + 1
  constructor <;> nlinarith [sq_nonneg (A i j + 1), sq_nonneg (A i j - 1), sq_nonneg (A i j)]

/-- For a finite population with real tuning derivatives `d`, linear Fisher information at a
positive definite noise covariance `A` is `dᵀ A⁻¹ d`. The expression uses the total matrix inverse;
its value at a singular matrix is zero by convention, not a boundary information value.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Eq. (5). -/
noncomputable def linearFisherInformation {n : ℕ} (d : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := d ⬝ᵥ (A⁻¹ *ᵥ d)

/-- For a finite population with fixed real tuning derivatives `d`, linear Fisher information is
convex on the cone of real positive definite noise covariances.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Theorem 2,
Methods, Remark 4. -/
theorem convexOn_linearFisherInformation {n : ℕ} (d : Fin n → ℝ) :
    ConvexOn ℝ {A | A.PosDef} (linearFisherInformation d) := by
  constructor
  · apply convex_iff_forall_pos.mpr
    intro A hA B hB a b ha hb _
    exact (Matrix.PosDef.smul hA ha).add_posSemidef ((Matrix.PosDef.posSemidef hB).smul hb.le)
  · intro A hA B hB a b ha hb hab
    have h := Matrix.dotProduct_inv_mulVec_convex_comb_le A B hA hB d d a ha (by linarith)
    have he : 1 - a = b := by linarith
    simpa only [he, ← add_smul, hab, one_smul, smul_eq_mul, linearFisherInformation] using h

private theorem continuousOn_fisher {n : ℕ} (d : Fin n → ℝ) :
    ContinuousOn (linearFisherInformation d) {A | A.PosDef} := by
  intro A hA
  have hi : ContinuousAt Inv.inv A := continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (Matrix.PosDef.det_pos hA).ne')
  have hq : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ => d ⬝ᵥ (B *ᵥ d)) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  exact (hq.continuousAt.comp hi).continuousWithinAt

/-- Fix a finite population with real tuning derivatives `d`. On any nonempty compact convex
region `R` of positive definite noise covariances, linear Fisher information attains a maximum
at an extreme point. For every maximizer, if any feasible point has lower information, the
maximizer lies on the boundary relative to the affine span of `R`. In particular `R` may fix
the diagonal variances or impose additional convex restrictions on the noise correlations.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Theorem 2 and
Remark 4; extreme-point attainment follows by the continuous Bauer maximum principle. -/
theorem linearFisherInformation_boundary_optimality {n : ℕ} (d : Fin n → ℝ)
    {R : Set (Matrix (Fin n) (Fin n) ℝ)} (hR : Convex ℝ R) (hk : IsCompact R) (hne : R.Nonempty)
    (hpd : ∀ A ∈ R, A.PosDef) :
    (∃ A ∈ R.extremePoints ℝ, IsMaxOn (linearFisherInformation d) R A) ∧
      ∀ A ∈ R, IsMaxOn (linearFisherInformation d) R A →
        (∃ B ∈ R, linearFisherInformation d B < linearFisherInformation d A) →
          A ∈ intrinsicFrontier ℝ R := by
  let : LocallyConvexSpace ℝ (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyConvexSpace ℝ (Fin n → Fin n → ℝ))
  have sub : R ⊆ {A | A.PosDef} := fun A hA => hpd A hA
  have hf := (convexOn_linearFisherInformation d).subset sub hR
  exact ⟨hf.exists_isMaxOn_extremePoint ((continuousOn_fisher d).mono sub) hk hne,
    fun _ hA hm hn => hf.isMaxOn_mem_intrinsicFrontier hA hm hn⟩

-- Give one pair of neurons correlation +1 or −1, leaving all other pairs independent.
-- The independent unit covariance is the midpoint of the two resulting matrices.
private theorem unitNoise_chord {n : ℕ} [Nontrivial (Fin n)] :
    ∃ P ∈ noiseCovariances (fun _ : Fin n => 1), ∃ Q ∈ noiseCovariances (fun _ => 1),
      P + Q = (2 : ℝ) • 1 ∧ P ≠ 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin n)
  let u (s : ℝ) (k : Fin n) : ℝ := if k = i then 1 else if k = j then s else 0
  let c (k : Fin n) : ℝ := if k = i ∨ k = j then 0 else 1
  let K (s : ℝ) := diagonal c + vecMulVec (u s) (u s)
  have hc : (diagonal c).PosSemidef := PosSemidef.diagonal fun k => by
    dsimp [c]
    split <;> norm_num
  have hp (s : ℝ) : (K s).PosSemidef := hc.add (by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (u s))
  have hd (s : ℝ) (hs : s * s = 1) : (K s).diag = fun _ => 1 := by
    funext k
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [K, diag, c, u, vecMulVec, hi, hj, hij.symm, hs]
  refine ⟨K 1, ⟨hp 1, hd 1 (by norm_num)⟩, K (-1), ⟨hp (-1), hd (-1) (by norm_num)⟩, ?_, ?_⟩
  · clear hp hd hc
    ext k l
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hli : l = i <;>
      by_cases hlj : l = j <;> by_cases hkl : k = l <;>
      simp_all [K, c, u, vecMulVec] <;> norm_num
  · intro heq
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) heq
    simp [K, c, u, vecMulVec, hij, hij.symm] at h

/-- The noise covariances with prescribed diagonal `v` and spectral floor `ε` are the real
matrices `A` with diagonal `v` for which `A − ε I` is positive semidefinite. For nonnegative
`ε` these are covariances; at `ε = 0` this is the full fixed-variance spectrahedron.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Theorem 2 and
Remark 4 (restriction to allowed regions); the explicit spectral-floor family is derived here. -/
def noiseCovariancesWithFloor {n : ℕ} (v : Fin n → ℝ) (ε : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | A.diag = v ∧ (A - ε • 1).PosSemidef}

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem positive_gap {n : ℕ} [Nonempty (Fin n)] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : ∃ t > (0 : ℝ), (A - t • 1).PosSemidef := by
  obtain ⟨t, ht, hle⟩ := (CFC.exists_pos_algebraMap_le_iff A hA.isHermitian).2
    (fun x hx => hA.isStrictlyPositive.spectrum_pos hx)
  exact ⟨t, ht, by simpa only [Algebra.algebraMap_eq_smul_one] using Matrix.le_iff.mp hle⟩

/-- In a finite population with at least two neurons, fix real variances `v` and a real floor `ε`.
At every extreme point `A` of the fixed-diagonal set `A − ε I ⪰ 0`, the shifted covariance
`A − ε I` is singular. In particular the extreme points at floor zero are singular. The result
concerns the full fixed-diagonal set, not its intersection with further constraints.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), “Optimal
correlations lie on boundaries”; the shifted determinant conclusion is derived here. -/
theorem det_sub_floor_of_extremePoint {n : ℕ} [Nontrivial (Fin n)] {v : Fin n → ℝ} {ε : ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (he : A ∈ (noiseCovariancesWithFloor v ε).extremePoints ℝ) :
    (A - ε • 1).det = 0 := by
  obtain ⟨hd, hps⟩ := extremePoints_subset he
  by_contra hn
  obtain ⟨t, ht, hgap⟩ := positive_gap (hps.posDef_iff_det_ne_zero.mpr hn)
  obtain ⟨P, hP, Q, hQ, hsum, hne⟩ := unitNoise_chord (n := n)
  let shift (C : Matrix (Fin n) (Fin n) ℝ) := A - t • 1 + t • C
  have hshift {C : Matrix (Fin n) (Fin n) ℝ} (hC : C ∈ noiseCovariances (fun _ => 1)) :
      shift C ∈ noiseCovariancesWithFloor v ε := by
    refine ⟨?_, ?_⟩
    · funext i
      change A i i - t * (1 : Matrix (Fin n) (Fin n) ℝ) i i + t * C i i = v i
      simp only [one_apply_eq, show C i i = 1 from congrFun hC.2 i, mul_one, sub_add_cancel]
      exact congrFun hd i
    · have h := hgap.add (hC.1.smul ht.le)
      convert h using 1
      dsimp [shift]
      abel
  have hseg : A ∈ openSegment ℝ (shift P) (shift Q) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    calc
      _ = A - t • 1 + (t / 2) • (P + Q) := by dsimp [shift]; module
      _ = A := by rw [hsum]; module
  have heq : shift P = A := he.2 (hshift hP) (hshift hQ) hseg
  apply hne
  have hc : t • P = t • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    change A - t • 1 + t • P = A at heq
    exact add_left_cancel (heq.trans (sub_add_cancel A (t • 1)).symm)
  exact (smul_right_injective _ ht.ne') hc

private theorem floor_eq_image {n : ℕ} (v : Fin n → ℝ) (ε : ℝ) :
    noiseCovariancesWithFloor v ε = (fun B => B + ε • 1) ''
      noiseCovariances (fun i => v i - ε) := by
  ext A
  constructor
  · rintro ⟨hd, hp⟩
    refine ⟨A - ε • 1, ⟨hp, ?_⟩, sub_add_cancel ..⟩
    funext i
    simp [diag, ← congrFun hd i]
  · rintro ⟨B, ⟨hp, hd⟩, rfl⟩
    refine ⟨?_, by simpa using hp⟩
    funext i
    change B.diag i + ε * (1 : Matrix (Fin n) (Fin n) ℝ) i i = v i
    rw [hd, one_apply_eq, mul_one]
    exact sub_add_cancel ..

/-- For at least two neurons with fixed variances `v` and slopes `d`, impose a positive spectral
floor `ε` not exceeding any variance. Linear Fisher information attains its maximum at an extreme
point `A` of this entire region, and there `det (A − ε I) = 0`: the floor is an eigenvalue of
`A`, not a zero eigenvalue of `A` itself.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Theorem 2,
Remark 4 and Eq. (5); the spectral-floor attainment and saturation are derived here. -/
theorem exists_fisher_max_with_saturated_floor {n : ℕ} [Nontrivial (Fin n)] (d v : Fin n → ℝ)
    {ε : ℝ} (he : 0 < ε) (hv : ∀ i, ε ≤ v i) :
    ∃ A ∈ (noiseCovariancesWithFloor v ε).extremePoints ℝ,
      IsMaxOn (linearFisherInformation d) (noiseCovariancesWithFloor v ε) A ∧
        (A - ε • 1).det = 0 := by
  let S := noiseCovariancesWithFloor v ε
  have hc : Convex ℝ S := by
    intro A hA B hB a b ha hb hab
    refine ⟨?_, ?_⟩
    · funext i
      change a * A.diag i + b * B.diag i = v i
      rw [hA.1, hB.1, ← add_mul, hab, one_mul]
    · replace hab : b = 1 - a := by linarith
      subst b
      convert (hA.2.smul ha).add (hB.2.smul hb) using 1
      module
  have hk : IsCompact S := by
    rw [show S = _ from floor_eq_image v ε]
    exact (isCompact_noiseCovariances _).image (continuous_id.add continuous_const)
  have hne : S.Nonempty := by
    rw [show S = _ from floor_eq_image v ε, Set.image_nonempty]
    exact ⟨diagonal _, PosSemidef.diagonal (fun i => sub_nonneg.mpr (hv i)), diag_diagonal _⟩
  have hpd (A) (hA : A ∈ S) : A.PosDef := by
    have h := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul he
    convert h.add_posSemidef hA.2 using 1
    abel
  obtain ⟨A, heA, hm⟩ := (linearFisherInformation_boundary_optimality d hc hk hne hpd).1
  exact ⟨A, heA, hm, det_sub_floor_of_extremePoint heA⟩

open Filter Topology in
/-- With at least two neurons, positive prescribed variances `v`, and arbitrary real tuning
slopes `d`, there is a sequence of positive definite noise covariances with that diagonal
converging to a singular feasible covariance. For each *fixed* positive definite feasible `B`,
all sufficiently late sequence elements have information at least that of `B`. Thus the sequence
approaches the supremum even when it is infinite; the inverse is never evaluated at the limit.

Sources: Hu, Zylberberg and Shea-Brown, PLoS Computational Biology 10 (2014), Theorem 2 and
Remark 4 for the positive definite region; the compactness and singular-limit argument is
derived here using a decreasing positive spectral floor. -/
theorem exists_singular_fisher_maximizing_sequence {n : ℕ} [Nontrivial (Fin n)]
    (d v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ Z ∈ noiseCovariances v, Z.det = 0 ∧ ∃ A : ℕ → Matrix (Fin n) (Fin n) ℝ,
      (∀ k, A k ∈ noiseCovariances v ∧ (A k).PosDef) ∧ Tendsto A atTop (𝓝 Z) ∧
      ∀ B ∈ noiseCovariances v, B.PosDef →
        ∀ᶠ k in atTop, linearFisherInformation d B ≤ linearFisherInformation d (A k) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  let ε (k : ℕ) := v i / ((k : ℝ) + 1)
  have hε (k) : 0 < ε k := div_pos (hv i) (by positivity)
  have hbound (k j) : ε k ≤ v j :=
    (div_le_self (hv i).le (by simp)).trans (hi j (Finset.mem_univ _))
  have hlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_const_nhds (x := v i)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose A hx hm hd using fun k => exists_fisher_max_with_saturated_floor d v (hε k) (hbound k)
  have hf k := extremePoints_subset (hx k)
  have hp (k) : (A k).PosDef := by
    have h := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul (hε k)
    convert h.add_posSemidef (hf k).2 using 1
    abel
  have hs (k) : A k ∈ noiseCovariances v := ⟨(hp k).posSemidef, (hf k).1⟩
  let : FirstCountableTopology (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → ℝ))
  obtain ⟨Z, hZ, φ, hφ, hconv⟩ := (isCompact_noiseCovariances v).tendsto_subseq hs
  have h0 := hlim.comp hφ.tendsto_atTop
  have hsub : Tendsto (fun k => A (φ k) - ε (φ k) • 1) atTop (𝓝 Z) := by
    simpa only [Function.comp_apply, zero_smul, sub_zero] using
      hconv.sub (h0.smul (tendsto_const_nhds (x := (1 : Matrix (Fin n) (Fin n) ℝ))))
  have hsing : Z.det = 0 := tendsto_nhds_unique_of_forall
    (continuous_id.matrix_det.continuousAt.tendsto.comp hsub) tendsto_const_nhds (fun k => hd (φ k))
  refine ⟨Z, hZ, hsing, A ∘ φ, fun k => ⟨hs _, hp _⟩, hconv, ?_⟩
  intro B hB hpd
  obtain ⟨δ, hδ, hgap⟩ := positive_gap hpd
  filter_upwards [h0.eventually_le_const hδ] with k hk
  apply hm (φ k)
  refine ⟨hB.2, ?_⟩
  change ε (φ k) ≤ δ at hk
  have hsmall := (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)).smul (sub_nonneg.mpr hk)
  convert hgap.add hsmall using 1
  module

end PopulationCode
