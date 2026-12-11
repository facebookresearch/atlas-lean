/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Semicontinuity.Hemicontinuity


/-! # Principal-minor signs exclude Turing bifurcations

For a Hurwitz matrix with nonnegative signed proper principal minors, the private
determinant lemmas expand a nonnegative diagonal perturbation into principal minors.
The spectral lemmas use characteristic-polynomial factorization and connectedness to
locate an imaginary-axis crossing between a stable matrix and a growing mode.

## Main results

* `WantedExt.Biology.PrincipalMinorTuringWanted.neg_one_pow_mul_det_sub_smul_diagonal_pos`
  proves determinant positivity, exclusion of zero from the spectrum, and an earlier
  nonzero imaginary conjugate pair for any growing mode.

The private lemmas are `det_add_diagonal`, `signed_det_pos`, `principal_minors_nonneg`,
`perturbation_det_pos`, `zero_not_mem_spectrum_of_signed_det_pos`, `exists_near_spectrum`,
`isOpen_growing`, `isOpen_stable`, `exists_axis_crossing`, and `conjugate_mem_spectrum`.

## References

E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39,
https://doi.org/10.1007/s00285-023-01870-3, Section 2, Definition 1 and Theorem 1.
-/

@[expose] public section

open Matrix Filter Topology

namespace WantedExt.Biology.PrincipalMinorTuringWanted

private theorem det_add_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Fin n → ℝ) :
    (A + diagonal q).det = ∑ s : Finset (Fin n),
      (∏ i ∈ sᶜ, q i) * (A.submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  classical
  change detRowAlternating ((fun i => A i) + (fun i => diagonal q i)) = _
  rw [detRowAlternating.map_add_univ]
  apply Finset.sum_congr rfl
  intro s _
  have heq : s.piecewise A (diagonal q) = fun i =>
      (if i ∈ s then 1 else q i) • (s.piecewise A (1 : Matrix (Fin n) (Fin n) ℝ)) i := by
    ext i j
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, diagonal, Matrix.one_apply]
  rw [heq, detRowAlternating.map_smul_univ]
  change (∏ i, if i ∈ s then 1 else q i) *
    (Matrix.of (s.piecewise A.row (1 : Matrix (Fin n) (Fin n) ℝ).row)).det = _
  rw [det_piecewise_one_eq_submatrix_det]
  congr 1
  calc
    (∏ i, if i ∈ s then 1 else q i) =
        ∏ i, if i ∈ sᶜ then q i else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [Finset.mem_compl, ite_not]
    _ = _ := by rw [Finset.prod_ite_mem, Finset.univ_inter]

private theorem signed_det_pos {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.IsHurwitz) : 0 < (-1) ^ n * J.det := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  have hroot : ∀ t : ℝ, 0 ≤ t → J.charpoly.eval t ≠ 0 := by
    intro t ht hz
    have hs : (t : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) := by
      rw [mem_spectrum_iff_isRoot_charpoly]
      change (J.map (algebraMap ℝ ℂ)).charpoly.eval (t : ℂ) = 0
      rw [charpoly_map, Polynomial.eval_map]
      simpa only [Complex.coe_algebraMap, hz, map_zero] using
        Polynomial.eval₂_at_apply (p := J.charpoly) (algebraMap ℝ ℂ) t
    have := hJ _ hs
    simpa using (not_lt_of_ge ht this)
  have htop : Tendsto J.charpoly.eval atTop atTop :=
    J.charpoly.tendsto_atTop_of_leadingCoeff_nonneg
      (by simp [charpoly_degree_eq_dim, Nat.pos_of_ne_zero hn])
      (by simp [J.charpoly_monic])
  obtain ⟨t, ht, hv⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htop.eventually (eventually_gt_atTop (0 : ℝ)))).exists
  have hpos : 0 < J.charpoly.eval 0 := by
    by_contra h
    have hle := le_of_not_gt h
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc (le_of_lt ht)
      J.charpoly.continuous.continuousOn ⟨hle, le_of_lt hv⟩
    exact hroot x hx.1 he
  simpa [eval_charpoly, det_neg] using hpos

private theorem principal_minors_nonneg {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.IsHurwitz)
    (hminor : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∀ w : Fin k → Fin n, StrictMono w →
      0 ≤ (-1) ^ k * (J.submatrix w w).det) (s : Finset (Fin n)) :
    0 ≤ ((-J).submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
  classical
  by_cases hs : s = Finset.univ
  · subst s
    rw [← det_piecewise_one_eq_submatrix_det]
    simp only [Finset.piecewise_univ]
    change 0 ≤ (-J).det
    simpa [det_neg] using (signed_det_pos J hJ).le
  by_cases hz : s.card = 0
  · have he : s = ∅ := Finset.card_eq_zero.mp hz
    subst s
    simp
  have hc : s.card < n := by
    simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hs)
  have hm := hminor s.card (Nat.one_le_iff_ne_zero.mpr hz)
    (Nat.le_sub_one_of_lt hc) (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl).strictMono
  have he := det_submatrix_equiv_self (s.orderIsoOfFin rfl).toEquiv
    (J.submatrix (Subtype.val : s → Fin n) Subtype.val)
  have he' : (J.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det =
      (J.submatrix (Subtype.val : s → Fin n) Subtype.val).det := he
  rw [he'] at hm
  change 0 ≤ (-(J.submatrix (Subtype.val : s → Fin n) Subtype.val)).det
  simpa [det_neg, Fintype.card_coe] using hm

private theorem perturbation_det_pos {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.IsHurwitz)
    (hminor : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∀ w : Fin k → Fin n, StrictMono w →
      0 ≤ (-1) ^ k * (J.submatrix w w).det)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (μ : ℝ) (hμ : 0 ≤ μ) :
    0 < (-1) ^ n * (J - μ • diagonal d).det := by
  classical
  have heq : -(J - μ • diagonal d) = -J + diagonal (fun i => μ * d i) := by
    ext i j
    by_cases hij : i = j <;> simp [diagonal, hij]; ring
  have hsign : (-(J - μ • diagonal d)).det =
      (-1) ^ n * (J - μ • diagonal d).det := by
    simpa only [Fintype.card_fin] using det_neg (J - μ • diagonal d)
  rw [← hsign, heq, det_add_diagonal]
  refine Finset.sum_pos' (fun s _ => mul_nonneg
    (Finset.prod_nonneg fun i _ => mul_nonneg hμ (hd i))
    (principal_minors_nonneg J hJ hminor s)) ⟨Finset.univ, Finset.mem_univ _, ?_⟩
  rw [Finset.compl_univ, Finset.prod_empty, one_mul,
    ← det_piecewise_one_eq_submatrix_det]
  simp only [Finset.piecewise_univ]
  change 0 < (-J).det
  simpa [det_neg] using signed_det_pos J hJ

private theorem zero_not_mem_spectrum_of_signed_det_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : 0 < (-1) ^ n * A.det) :
    (0 : ℂ) ∉ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  have hd : A.det ≠ 0 := by
    intro h
    simp [h] at hA
  rw [spectrum.notMem_iff, map_zero, zero_sub, Matrix.isUnit_iff_isUnit_det,
    det_neg]
  rw [show (A.map (algebraMap ℝ ℂ)).det = (algebraMap ℝ ℂ) A.det from
    ((algebraMap ℝ ℂ).map_det A).symm]
  exact (isUnit_neg_one.pow _).mul (isUnit_iff_ne_zero.mpr (by
    simpa only [Complex.coe_algebraMap] using Complex.ofReal_ne_zero.mpr hd))

private theorem exists_near_spectrum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (z : ℂ) (ε : ℝ) (hε : 0 < ε) (hsmall : ‖B.charpoly.eval z‖ < ε ^ n) :
    ∃ w ∈ spectrum ℂ B, dist w z < ε := by
  classical
  by_contra h
  push Not at h
  have hc : B.charpoly.roots.card = n := by
    rw [← (IsAlgClosed.splits B.charpoly).natDegree_eq_card_roots]
    simp
  have hv : ‖B.charpoly.eval z‖ = (B.charpoly.roots.map fun w => ‖z - w‖).prod := by
    rw [(IsAlgClosed.splits B.charpoly).eval_eq_prod_roots_of_monic B.charpoly_monic,
      Multiset.norm_prod, Multiset.map_map]
    rfl
  have hprod := Multiset.prod_map_le_prod_map₀ (s := B.charpoly.roots)
    (fun _ => ε) (fun w => ‖z - w‖) (fun _ _ => hε.le) (fun w hw => by
      have hw' : w ∈ spectrum ℂ B := mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hw)
      simpa only [dist_eq_norm, norm_sub_rev] using h w hw')
  have hbound : ε ^ n ≤ ‖B.charpoly.eval z‖ := by
    simpa only [Multiset.map_const', Multiset.prod_replicate, hc, ← hv] using hprod
  exact not_lt_of_ge hbound hsmall

private theorem isOpen_growing {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : Continuous M) :
    IsOpen {t | ∃ z ∈ spectrum ℂ (M t), 0 < z.re} := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨z, hz, hzr⟩
  have hε : 0 < z.re / 2 := half_pos hzr
  have hcont : Continuous (fun t => ‖((scalar (Fin n) z) - M t).det‖) :=
    (continuous_const.sub hM).matrix_det.norm
  have hz0 : ((scalar (Fin n) z) - M t).det = 0 := by
    rw [← eval_charpoly]
    exact mem_spectrum_iff_isRoot_charpoly.mp hz
  have hev : ∀ᶠ s in 𝓝 t, ‖((scalar (Fin n) z) - M s).det‖ < (z.re / 2) ^ n :=
    (hcont.tendsto t).eventually_lt_const (by simpa only [hz0, norm_zero] using pow_pos hε n)
  filter_upwards [hev] with s hs
  obtain ⟨w, hw, hnear⟩ := exists_near_spectrum (M s) z (z.re / 2) hε
    (by simpa only [eval_charpoly] using hs)
  refine ⟨w, hw, ?_⟩
  have hnorm : z.re - w.re ≤ ‖w - z‖ := by
    rw [norm_sub_rev]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm (z - w))
  rw [dist_eq_norm] at hnear
  linarith

private theorem isOpen_stable {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : Continuous M) :
    IsOpen {t | ∀ z ∈ spectrum ℂ (M t), z.re < 0} := by
  let := Matrix.linftyOpNormedRing (n := Fin n) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (n := Fin n) (α := ℂ) (R := ℂ)
  rw [isOpen_iff_mem_nhds]
  intro t ht
  exact ((upperHemicontinuous_spectrum ℂ (Matrix (Fin n) (Fin n) ℂ)).comp hM).forall_isOpen
    t {z | z.re < 0} (isOpen_lt Complex.continuous_re continuous_const) ht

private theorem exists_axis_crossing {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : Continuous M) (μ : ℝ) (hμ : 0 < μ)
    (hzero : ∀ z ∈ spectrum ℂ (M 0), z.re < 0)
    (hgrow : ∃ z ∈ spectrum ℂ (M μ), 0 < z.re) :
    ∃ ν : ℝ, 0 < ν ∧ ν < μ ∧ ∃ z ∈ spectrum ℂ (M ν), z.re = 0 := by
  classical
  by_contra h
  push Not at h
  let U := {t | ∀ z ∈ spectrum ℂ (M t), z.re < 0}
  let V := {t | ∃ z ∈ spectrum ℂ (M t), 0 < z.re}
  have hu : IsOpen U := isOpen_stable M hM
  have hv : IsOpen V := isOpen_growing M hM
  have huv : Disjoint U V := by
    rw [Set.disjoint_left]
    rintro t ht ⟨z, hz, hzr⟩
    exact (not_lt_of_gt (ht z hz)) hzr
  have hcover : Set.Icc (0 : ℝ) μ ⊆ U ∪ V := by
    intro t ht
    by_cases h0 : t = 0
    · subst t
      exact Or.inl hzero
    by_cases h1 : t = μ
    · subst t
      exact Or.inr hgrow
    by_cases hs : ∀ z ∈ spectrum ℂ (M t), z.re < 0
    · exact Or.inl hs
    · push Not at hs
      obtain ⟨z, hz, hzr⟩ := hs
      refine Or.inr ⟨z, hz, lt_of_le_of_ne hzr ?_⟩
      exact Ne.symm (h t (lt_of_le_of_ne ht.1 (Ne.symm h0))
        (lt_of_le_of_ne ht.2 h1) z hz)
  rcases IsPreconnected.subset_or_subset hu hv huv hcover isPreconnected_Icc with hs | hs
  · obtain ⟨z, hz, hzr⟩ := hgrow
    exact (not_lt_of_gt (hs ⟨hμ.le, le_rfl⟩ z hz)) hzr
  · obtain ⟨z, hz, hzr⟩ := hs ⟨le_rfl, hμ.le⟩
    exact (not_lt_of_gt (hzero z hz)) hzr

private theorem conjugate_mem_spectrum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    star z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  have heq : star (A.map (algebraMap ℝ ℂ)) = (A.map (algebraMap ℝ ℂ)).transpose := by
    ext i j
    simp [Matrix.star_apply, Complex.coe_algebraMap]
  have hstar : star z ∈ spectrum ℂ (star (A.map (algebraMap ℝ ℂ))) := by
    rw [spectrum.map_star]
    exact Set.mem_star.mpr (by simpa only [star_star] using hz)
  simpa only [heq, spectrum_transpose] using hstar

/-- **Principal-minor signs exclude Turing bifurcation** (Villar-Sepúlveda–Champneys 2023,
Theorem 1). Let `J` be a real `n × n` matrix that is stable without diffusion (`J.IsHurwitz`:
every complex eigenvalue has negative real part), and suppose `(-1)ᵏ M_{i₁ ⋯ iₖ} ≥ 0` for every
`k = 1, …, n - 1` and every increasing word `i₁ < ⋯ < iₖ`, where `M_{i₁ ⋯ iₖ}` is the principal
minor of `J` on rows and columns `i₁, …, iₖ` (the determinant of `J.submatrix w w` for the
strictly increasing `w : Fin k → Fin n`). Fix a diagonal diffusion matrix `D = diagonal d` with
`d ≥ 0` and let `μ > 0`. Then

* `(-1)ⁿ det (J - μ D) > 0`;
* hence `0` is not an eigenvalue of `J - μ D` (no Turing neutral mode), so for no choice of
  diffusion rates does a real eigenvalue reach or cross `0`: there is no Turing bifurcation;
* any growing mode can only arise after a wave neutral mode: if `J - μ D` has an eigenvalue with
  positive real part, then for the same `J` and `D` there are `ν` with `0 < ν < μ` and a real
  `ω ≠ 0` such that `± i ω` are eigenvalues of `J - ν D`.

Nothing further is claimed about wave neutral modes or wave instabilities.

The stability hypothesis enters through `(-1)ⁿ det J > 0`, the term of the principal-minor
expansion of `(-1)ⁿ det (J - μ D)` with no diffusion factor; the remaining terms are
nonnegative by the sign conditions. The last claim follows since the eigenvalues of `J - ν D`
depend continuously on `ν`, lie in the open left half-plane at `ν = 0`, and never equal `0`.

Sources: E. Villar-Sepúlveda and A. R. Champneys, *General conditions for Turing and wave
instabilities in reaction–diffusion systems*, J. Math. Biol. 86 (2023), 39,
https://doi.org/10.1007/s00285-023-01870-3, Section 2, Definition 1 and Theorem 1. -/
public theorem neg_one_pow_mul_det_sub_smul_diagonal_pos {n : ℕ}
    (J : Matrix (Fin n) (Fin n) ℝ) (hJ : J.IsHurwitz)
    (hminor : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 → ∀ w : Fin k → Fin n, StrictMono w →
      0 ≤ (-1) ^ k * (J.submatrix w w).det)
    (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) (μ : ℝ) (hμ : 0 < μ) :
    0 < (-1) ^ n * (J - μ • diagonal d).det ∧
      (0 : ℂ) ∉ spectrum ℂ ((J - μ • diagonal d).map (algebraMap ℝ ℂ)) ∧
      ((∃ z ∈ spectrum ℂ ((J - μ • diagonal d).map (algebraMap ℝ ℂ)), 0 < z.re) →
        ∃ ν : ℝ, 0 < ν ∧ ν < μ ∧ ∃ ω : ℝ, ω ≠ 0 ∧
          (ω : ℂ) * Complex.I ∈ spectrum ℂ ((J - ν • diagonal d).map (algebraMap ℝ ℂ)) ∧
          -((ω : ℂ) * Complex.I) ∈ spectrum ℂ ((J - ν • diagonal d).map (algebraMap ℝ ℂ))) := by
  have hdet := perturbation_det_pos J hJ hminor d hd μ hμ.le
  refine ⟨hdet, zero_not_mem_spectrum_of_signed_det_pos _ hdet, ?_⟩
  intro hgrow
  have hcont : Continuous (fun t : ℝ =>
      (J - t • diagonal d).map (algebraMap ℝ ℂ)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    change Continuous (fun t : ℝ => (algebraMap ℝ ℂ) (J i j - t * diagonal d i j))
    simpa only [Complex.coe_algebraMap, Function.comp_def, Pi.sub_apply, Pi.mul_apply, id_eq]
      using Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_id.mul continuous_const))
  obtain ⟨ν, hν, hνμ, z, hz, hzr⟩ := exists_axis_crossing
    (fun t => (J - t • diagonal d).map (algebraMap ℝ ℂ)) hcont μ hμ
    (by simpa only [zero_smul, sub_zero, Matrix.IsHurwitz] using hJ) hgrow
  have hnz : z ≠ 0 := by
    intro hz0
    have hn := zero_not_mem_spectrum_of_signed_det_pos _
      (perturbation_det_pos J hJ hminor d hd ν hν.le)
    exact hn (hz0 ▸ hz)
  have hω : z.im ≠ 0 := by
    intro hi
    apply hnz
    apply Complex.ext <;> simp [hzr, hi]
  have heq : (z.im : ℂ) * Complex.I = z := by
    apply Complex.ext <;> simp [hzr]
  refine ⟨ν, hν, hνμ, z.im, hω, ?_, ?_⟩
  · rwa [heq]
  · have hc := conjugate_mem_spectrum (J - ν • diagonal d) z hz
    rw [← heq] at hc
    simpa using hc

end WantedExt.Biology.PrincipalMinorTuringWanted
