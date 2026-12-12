/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Componentwise weighted distance to a singular real matrix

An entry of an invertible matrix may change by at most a common scale times its prescribed
nonnegative weight. A zero weight fixes that entry. The Poljak–Rohn formula uses the largest
absolute **real** eigenvalue among finitely many signed matrices. A positive maximum gives
an attained least scale, whereas a zero maximum means that no finite perturbation suffices.
-/

open Finset
open scoped ENNReal

namespace Matrix.WeightedRadius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def signVal (b : Bool) : ℝ := if b then 1 else -1

private noncomputable def signed (Δ : Matrix ι ι ℝ) (y z : ι → Bool) :=
  Matrix.diagonal (fun i ↦ signVal (y i)) * Δ * Matrix.diagonal (fun j ↦ signVal (z j))

private noncomputable def pencil (A Δ : Matrix ι ι ℝ) (r : ℝ) (u : ι → ℝ) (z : ι → Bool) :
    Matrix ι ι ℝ := Matrix.of fun i j ↦ A i j - r * u i * Δ i j * signVal (z j)

/-- **Largest absolute real eigenvalue.**

For a finite square real matrix $M$, take the largest $|μ|$ over its real eigenvalues;
return zero when there are none. Nonreal complex eigenvalues are not considered.

Source: D. Hartman and M. Hladík, *Regularity radius: Properties, approximation and a not a
priori exponential algorithm*, Electronic Journal of Linear Algebra 33 (2018), 122–136,
[DOI](https://doi.org/10.13001/1081-3810.3749), read in
[arXiv:1806.09988v1, (4), pp. 2–3](https://arxiv.org/pdf/1806.09988v1#page=2).
The authors define this real spectral radius immediately after (4), p. 3. -/
@[expose] public noncomputable def realEigenRadius (M : Matrix ι ι ℝ) : ℝ :=
  (insert 0 M.charpoly.roots.toFinset).sup' (Finset.insert_nonempty _ _) abs

private theorem mem_roots_toFinset_iff (M : Matrix ι ι ℝ) {μ : ℝ} :
    μ ∈ M.charpoly.roots.toFinset ↔ μ ∈ spectrum ℝ M := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots M.charpoly_monic.ne_zero,
    Matrix.mem_spectrum_iff_isRoot_charpoly]

private theorem realEigenRadius_nonneg (M : Matrix ι ι ℝ) : 0 ≤ realEigenRadius M := by
  unfold realEigenRadius
  simpa only [abs_zero] using
    Finset.le_sup' abs (Finset.mem_insert_self 0 M.charpoly.roots.toFinset)

private theorem abs_le_realEigenRadius {M : Matrix ι ι ℝ} {μ : ℝ} (hμ : μ ∈ spectrum ℝ M) :
    |μ| ≤ realEigenRadius M :=
  Finset.le_sup' abs (Finset.mem_insert_of_mem ((mem_roots_toFinset_iff M).2 hμ))

/- A positive real eigenvalue radius is attained by an actual eigenvalue. -/
private theorem exists_abs_eq_realEigenRadius {M : Matrix ι ι ℝ} (h : 0 < realEigenRadius M) :
    ∃ μ ∈ spectrum ℝ M, |μ| = realEigenRadius M := by
  obtain ⟨μ, hμ, hmax⟩ :=
    Finset.exists_mem_eq_sup' (Finset.insert_nonempty 0 M.charpoly.roots.toFinset) abs
  change realEigenRadius M = |μ| at hmax
  rcases Finset.mem_insert.mp hμ with rfl | hroot
  · simp [hmax] at h
  · exact ⟨μ, (mem_roots_toFinset_iff M).1 hroot, hmax.symm⟩

/-- **Maximum real eigenvalue radius over sign pairs.**

For finite real square matrices $A,Δ$ with $A$ invertible, form $A^{-1}D_yΔD_z$ for every
pair of sign vectors $y,z$ (the diagonal of $D_y$ is $y$). Take the maximum of their
real eigenvalue radii, each zero if the real spectrum is empty. Boolean true encodes $+1$.

Source: D. Hartman and M. Hladík, *Regularity radius: Properties, approximation and a not a
priori exponential algorithm*, Electronic Journal of Linear Algebra 33 (2018), 122–136,
[DOI](https://doi.org/10.13001/1081-3810.3749), read in
[arXiv:1806.09988v1, (4), pp. 2–3](https://arxiv.org/pdf/1806.09988v1#page=2).
This is the denominator in (4), which they attribute to Poljak and Rohn [18] (not read). -/
@[expose] public noncomputable def maxSignedRadius (A Δ : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : (ι → Bool) × (ι → Bool) ↦
    realEigenRadius (A⁻¹ * (diagonal (fun i ↦ if p.1 i then 1 else -1) * Δ *
      diagonal (fun j ↦ if p.2 j then 1 else -1)))

private theorem realEigenRadius_le_maxSignedRadius (A Δ : Matrix ι ι ℝ) (y z : ι → Bool) :
    realEigenRadius (A⁻¹ * signed Δ y z) ≤ maxSignedRadius A Δ :=
  Finset.le_sup' (fun p : (ι → Bool) × (ι → Bool) ↦ realEigenRadius (A⁻¹ * signed Δ p.1 p.2))
    (Finset.mem_univ (y, z))

private theorem maxSignedRadius_nonneg (A Δ : Matrix ι ι ℝ) : 0 ≤ maxSignedRadius A Δ :=
  (realEigenRadius_nonneg _).trans
    (realEigenRadius_le_maxSignedRadius A Δ (fun _ ↦ false) (fun _ ↦ false))

private theorem abs_le_maxSignedRadius {A Δ : Matrix ι ι ℝ} {y z : ι → Bool} {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (A⁻¹ * signed Δ y z)) : |μ| ≤ maxSignedRadius A Δ :=
  (abs_le_realEigenRadius hμ).trans (realEigenRadius_le_maxSignedRadius A Δ y z)

/- If the maximum signed radius is positive, a sign pair and a real eigenvalue attain it. -/
private theorem exists_abs_eq_maxSignedRadius {A Δ : Matrix ι ι ℝ} (h : 0 < maxSignedRadius A Δ) :
    ∃ (y z : ι → Bool) (μ : ℝ),
      μ ∈ spectrum ℝ (A⁻¹ * signed Δ y z) ∧ |μ| = maxSignedRadius A Δ := by
  obtain ⟨⟨y, z⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : (ι → Bool) × (ι → Bool) ↦ realEigenRadius (A⁻¹ * signed Δ p.1 p.2))
  change maxSignedRadius A Δ = realEigenRadius (A⁻¹ * signed Δ y z) at hmax
  obtain ⟨μ, hμ, heq⟩ := exists_abs_eq_realEigenRadius (hmax ▸ h)
  exact ⟨y, z, μ, hμ, heq.trans hmax.symm⟩

/- A singular perturbation in the entrywise box gives a singular pencil with one
sign per column and a coefficient in `[-1, 1]` per row. -/
private theorem exists_pencil_kernel (A Δ E : Matrix ι ι ℝ) (r : ℝ)
    (hΔ : ∀ i j, 0 ≤ Δ i j) (hr : 0 ≤ r) (hE : ∀ i j, |E i j| ≤ r * Δ i j)
    (hdet : (A + E).det = 0) :
    ∃ (z : ι → Bool) (u : ι → ℝ), (∀ i, |u i| ≤ 1) ∧ (pencil A Δ r u z).det = 0 := by
  classical
  obtain ⟨x, hx, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let z (j : ι) := if 0 ≤ x j then true else false
  have hz (j : ι) : signVal (z j) * x j = |x j| := by
    by_cases h : 0 ≤ x j
    · simp [z, signVal, h, abs_of_nonneg h]
    · simp [z, signVal, h, abs_of_neg (lt_of_not_ge h)]
  let R (i : ι) := ∑ j, r * Δ i j * |x j|
  have hR (i : ι) : 0 ≤ R i :=
    sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg hr (hΔ i j)) (abs_nonneg _)
  have hbound (i : ι) : |(A *ᵥ x) i| ≤ R i := by
    rw [Matrix.add_mulVec] at hker
    have hi : (A *ᵥ x) i + (E *ᵥ x) i = 0 := congrFun hker i
    rw [eq_neg_of_add_eq_zero_left hi, abs_neg]
    calc
      |∑ j, E i j * x j| ≤ ∑ j, |E i j * x j| := abs_sum_le_sum_abs _ _
      _ ≤ R i := sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
  -- Real division makes the chosen coefficient zero on a row of zero radius.
  let u (i : ι) := (A *ᵥ x) i / R i
  have hu (i : ι) : |u i| ≤ 1 := by
    by_cases h : R i = 0
    · simp [u, h]
    · simp only [u, abs_div, abs_of_nonneg (hR i)]
      exact (div_le_one (lt_of_le_of_ne (hR i) (Ne.symm h))).mpr (hbound i)
  have hrow (i : ι) : u i * R i = (A *ᵥ x) i := by
    by_cases h : R i = 0
    · have hi : (A *ᵥ x) i = 0 :=
        abs_eq_zero.mp (le_antisymm (h ▸ hbound i) (abs_nonneg _))
      simp [h, hi]
    · exact div_mul_cancel₀ _ h
  refine ⟨z, u, hu, Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, ?_⟩⟩
  funext i
  change (∑ j, (A i j - r * u i * Δ i j * signVal (z j)) * x j) = 0
  simp only [sub_mul, sum_sub_distrib]
  apply sub_eq_zero.mpr
  calc
    (∑ j, A i j * x j) = u i * R i := (hrow i).symm
    _ = ∑ j, r * u i * Δ i j * signVal (z j) * x j := by
      simp only [R, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [← hz j]
      ring

/- At a sign vertex, the pencil is the corresponding signed perturbation of `A`. -/
private theorem pencil_signVal (A Δ : Matrix ι ι ℝ) (r : ℝ) (y z : ι → Bool) :
    pencil A Δ r (fun i ↦ signVal (y i)) z = A - r • signed Δ y z := by
  ext i j
  simp [pencil, signed, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc]

/- A singular pencil in the row cube has a signed vertex whose determinant, multiplied by
`A.det`, is nonpositive. The column signs stay fixed. -/
private theorem exists_signed_vertex_of_det_pencil_eq_zero (A Δ : Matrix ι ι ℝ) (r : ℝ)
    (u : ι → ℝ) (z : ι → Bool) (h : ∀ i, |u i| ≤ 1) (hsing : (pencil A Δ r u z).det = 0) :
    ∃ y : ι → Bool, A.det * (A - r • signed Δ y z).det ≤ 0 := by
  classical
  let w (i : ι) (b : Bool) : ℝ := if b then (1 + u i) / 2 else (1 - u i) / 2
  let row (i : ι) (b : Bool) (j : ι) := A i j - r * signVal b * Δ i j * signVal (z j)
  let D : (ι → ι → ℝ) →ₘₗ[ℝ] ℝ := Matrix.detRowAlternating.toMultilinearMap
  have hrows : pencil A Δ r u z = fun i ↦ ∑ b : Bool, w i b • row i b := by
    ext i j
    cases hz : z j <;> simp [pencil, w, row, signVal, hz] <;> ring
  have hexpand : (pencil A Δ r u z).det =
      ∑ y : ι → Bool, (∏ i, w i (y i)) * (A - r • signed Δ y z).det := by
    change D (pencil A Δ r u z) = _
    rw [hrows, D.map_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← pencil_signVal]
    change D _ = _ * D (fun i ↦ row i (y i))
    simpa only [RingHom.id_apply, smul_eq_mul] using
      D.map_smul_univ (fun i ↦ w i (y i)) (fun i ↦ row i (y i))
  by_contra! hpos
  have hw (i : ι) (b : Bool) : 0 ≤ w i b := by
    obtain ⟨hl, hu⟩ := abs_le.mp (h i)
    cases b <;> simp [w] <;> linarith
  -- Choosing the sign of each coordinate gives a vertex of strictly positive weight,
  -- even when some of the other weights vanish on the boundary of the cube.
  let y₀ (i : ι) := if 0 ≤ u i then true else false
  have hw₀ (i : ι) : 0 < w i (y₀ i) := by
    by_cases hi : 0 ≤ u i <;> simp [w, y₀, hi] <;> linarith
  have hsum : 0 < ∑ y : ι → Bool, (∏ i, w i (y i)) * (A.det * (A - r • signed Δ y z).det) := by
    apply Finset.sum_pos'
    · exact fun y _ ↦ mul_nonneg (Finset.prod_nonneg fun i _ ↦ hw i (y i)) (hpos y).le
    · exact ⟨y₀, Finset.mem_univ _, mul_pos (Finset.prod_pos fun i _ ↦ hw₀ i) (hpos y₀)⟩
  simp_rw [mul_left_comm (∏ i, w i _) A.det] at hsum
  rw [← Finset.mul_sum, ← hexpand, hsing, mul_zero] at hsum
  exact lt_irrefl _ hsum

section

variable (A B : Matrix ι ι ℝ)

/- The pencil is singular at a nonzero `t` exactly when `t⁻¹` belongs to the real spectrum. -/
private theorem det_sub_smul_eq_zero_iff_inv_mem_spectrum (hA : A.det ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    (A - t • B).det = 0 ↔ t⁻¹ ∈ spectrum ℝ (A⁻¹ * B) := by
  have hfac : A - t • B = A * (t • (t⁻¹ • (1 : Matrix ι ι ℝ) - A⁻¹ * B)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht, one_smul, mul_sub, mul_one, mul_smul_comm,
      A.mul_nonsing_inv_cancel_left B (isUnit_iff_ne_zero.mpr hA)]
  rw [hfac, Matrix.det_mul, Matrix.det_smul, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, Algebra.algebraMap_eq_smul_one]
  simp [hA, ht]

/- If the endpoint determinant is zero or has the opposite sign to `A.det`, the pencil has a
singular parameter in `(0, r]`. -/
private theorem crossing (hA : A.det ≠ 0) {r : ℝ} (hr : 0 ≤ r)
    (hend : A.det * (A - r • B).det ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ t ≤ r ∧ (A - t • B).det = 0 := by
  let f (t : ℝ) := A.det * (A - t • B).det
  have hf : Continuous f :=
    continuous_const.mul (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have hstart : 0 < f 0 := by simpa [f] using mul_self_pos.mpr hA
  obtain ⟨t, ht, hz⟩ := intermediate_value_Ioc' hr hf.continuousOn ⟨hend, hstart⟩
  exact ⟨t, ht.1, ht.2, (mul_eq_zero.mp hz).resolve_left hA⟩

end

private lemma signed_abs (Δ : Matrix ι ι ℝ) (hp : ∀ i j, 0 ≤ Δ i j) (y z : ι → Bool) (i j : ι) :
    |signed Δ y z i j| = Δ i j := by
  rw [signed, Matrix.mul_diagonal, Matrix.diagonal_mul]
  cases y i <;> cases z j <;> simp [signVal, abs_of_nonneg (hp _ _)]

/-- **A signed perturbation attaining the weighted distance.**

For an invertible real matrix $A$ with nonnegative weights $Δ$, suppose the maximum $m$
of the real spectral radii of $A^{-1}D_yΔD_z$ over diagonal sign matrices is positive.
There are signs $y,z$ and a real eigenvalue $μ$ of $A^{-1}D_yΔD_z$ with $|μ|=m$ such that
$E=-μ^{-1}D_yΔD_z$ makes $A+E$ singular. Every entry satisfies $|E_{ij}|=Δ_{ij}/m$.

Source: D. Hartman and M. Hladík, *Regularity radius: Properties, approximation and a not a
priori exponential algorithm*, Electronic Journal of Linear Algebra 33 (2018), 122–136,
[DOI](https://doi.org/10.13001/1081-3810.3749), read in
[arXiv:1806.09988v1, (4), pp. 2–3](https://arxiv.org/pdf/1806.09988v1#page=2).
They state the radius formula, crediting Poljak and Rohn [18] (not read). This witness follows
here by factoring the matrix pencil at the reciprocal of a maximizing eigenvalue. -/
public theorem exists_signed_minimizer (A Δ : Matrix ι ι ℝ) (hA : A.det ≠ 0)
    (hΔ : ∀ i j, 0 ≤ Δ i j) (hM : 0 < maxSignedRadius A Δ) :
    ∃ (y z : ι → Bool) (μ : ℝ),
      let B := diagonal (fun i ↦ if y i then 1 else -1) * Δ *
        diagonal (fun j ↦ if z j then 1 else -1)
      let E := -(μ⁻¹ • B)
      μ ∈ spectrum ℝ (A⁻¹ * B) ∧ |μ| = maxSignedRadius A Δ ∧
        (A + E).det = 0 ∧ ∀ i j, |E i j| = (maxSignedRadius A Δ)⁻¹ * Δ i j := by
  obtain ⟨y, z, μ, hμ, hm⟩ := exists_abs_eq_maxSignedRadius hM
  have hn : μ ≠ 0 := abs_pos.mp (by rwa [hm])
  refine ⟨y, z, μ, hμ, hm, ?_, ?_⟩
  · change (A - μ⁻¹ • signed Δ y z).det = 0
    exact (det_sub_smul_eq_zero_iff_inv_mem_spectrum A _ hA (inv_ne_zero hn)).mpr (by simpa)
  · intro i j
    change |(-(μ⁻¹ • signed Δ y z)) i j| = _
    simp only [Matrix.neg_apply, abs_neg, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      hm, signed_abs Δ hΔ]

private lemma loss_iff {A Δ : Matrix ι ι ℝ} (hA : A.det ≠ 0) (hΔ : ∀ i j, 0 ≤ Δ i j)
    {r : ℝ} (hr : 0 ≤ r) :
    (∃ E : Matrix ι ι ℝ, (∀ i j, |E i j| ≤ r * Δ i j) ∧ (A + E).det = 0) ↔
      1 ≤ r * maxSignedRadius A Δ := by
  constructor
  · rintro ⟨E, hE, hdet⟩
    obtain ⟨z, u, hu, hzero⟩ := exists_pencil_kernel A Δ E r hΔ hr hE hdet
    obtain ⟨y, hy⟩ := exists_signed_vertex_of_det_pencil_eq_zero A Δ r u z hu hzero
    obtain ⟨t, ht, htr, hsing⟩ := crossing A _ hA hr hy
    have hμ := (det_sub_smul_eq_zero_iff_inv_mem_spectrum A _ hA ht.ne').mp hsing
    have hmax := abs_le_maxSignedRadius hμ
    rw [abs_of_pos (inv_pos.mpr ht)] at hmax
    exact ((inv_le_iff_one_le_mul₀' ht).mp hmax).trans
      (mul_le_mul_of_nonneg_right htr (maxSignedRadius_nonneg _ _))
  · intro h
    have hM : 0 < maxSignedRadius A Δ := pos_of_mul_pos_right (zero_lt_one.trans_le h) hr
    obtain ⟨y, z, μ, _, _, hsing, he⟩ := exists_signed_minimizer A Δ hA hΔ hM
    refine ⟨-(μ⁻¹ • signed Δ y z), fun i j ↦ ?_, hsing⟩
    exact (he i j).le.trans (mul_le_mul_of_nonneg_right
      ((inv_le_iff_one_le_mul₀ hM).mpr h) (hΔ _ _))

private abbrev scaleSet (A Δ : Matrix ι ι ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ E : Matrix ι ι ℝ, (∀ i j, |E i j| ≤ r * Δ i j) ∧ (A + E).det = 0}

private lemma radius_cases {A Δ : Matrix ι ι ℝ} (hA : A.det ≠ 0) (hΔ : ∀ i j, 0 ≤ Δ i j) :
    (maxSignedRadius A Δ = 0 → scaleSet A Δ = ∅) ∧
      (0 < maxSignedRadius A Δ → IsLeast (scaleSet A Δ) (maxSignedRadius A Δ)⁻¹) := by
  constructor
  · intro hz
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨hr, h⟩
    have hp := (loss_iff hA hΔ hr).mp h
    norm_num [hz] at hp
  · intro hm
    refine ⟨⟨(inv_pos.mpr hm).le, (loss_iff hA hΔ (inv_pos.mpr hm).le).mpr ?_⟩, ?_⟩
    · rw [inv_mul_cancel₀ hm.ne']
    · rintro r ⟨hr, h⟩
      exact (inv_le_iff_one_le_mul₀ hm).mpr ((loss_iff hA hΔ hr).mp h)

private noncomputable def radius (A Δ : Matrix ι ι ℝ) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal '' scaleSet A Δ)

private lemma formula {A Δ : Matrix ι ι ℝ} (hA : A.det ≠ 0) (hΔ : ∀ i j, 0 ≤ Δ i j) :
    radius A Δ = (ENNReal.ofReal (maxSignedRadius A Δ))⁻¹ := by
  obtain ⟨hz, hp⟩ := radius_cases hA hΔ
  rcases (maxSignedRadius_nonneg A Δ).eq_or_lt with h | h
  · simp [radius, hz h.symm, h.symm]
  · have hmin := hp h
    have hh : IsLeast (ENNReal.ofReal '' scaleSet A Δ)
        (ENNReal.ofReal (maxSignedRadius A Δ)⁻¹) := by
      refine ⟨Set.mem_image_of_mem _ hmin.1, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      exact ENNReal.ofReal_le_ofReal (hmin.2 hr)
    rw [radius, hh.csInf_eq, ENNReal.ofReal_inv_of_pos h]

/-- **Agreement with the spectral radius over the reals.**

For a finite real square matrix $M$, the finite maximum of the absolute values of its
real eigenvalues, with zero adjoined, equals Mathlib’s spectral radius taken over $ℝ$.
The equality is in the extended nonnegative reals.

Source: D. Hartman and M. Hladík, *Regularity radius: Properties, approximation and a not a
priori exponential algorithm*, Electronic Journal of Linear Algebra 33 (2018), 122–136,
[DOI](https://doi.org/10.13001/1081-3810.3749), read in
[arXiv:1806.09988v1, (4), pp. 2–3](https://arxiv.org/pdf/1806.09988v1#page=2).
The identification of their real spectral radius with Mathlib’s definition is proved here. -/
public theorem ofReal_realEigenRadius (M : Matrix ι ι ℝ) :
    ENNReal.ofReal (realEigenRadius M) = spectralRadius ℝ M := by
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · rcases (realEigenRadius_nonneg M).eq_or_lt with h | h
    · simp [← h]
    · obtain ⟨μ, hμ, hmax⟩ := exists_abs_eq_realEigenRadius h
      rw [← hmax, ← Real.eNorm_eq_ofReal_abs]
      exact le_iSup₂ (f := fun r (_ : r ∈ spectrum ℝ M) ↦ (‖r‖₊ : ℝ≥0∞)) μ hμ
  · refine iSup₂_le fun μ hμ ↦ ?_
    change ‖μ‖ₑ ≤ ENNReal.ofReal (realEigenRadius M)
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_le_realEigenRadius hμ)

/-- **Poljak–Rohn componentwise distance to singularity.**

Let $A$ be an invertible finite real square matrix and $Δ$ a matrix of nonnegative weights.
Let $S$ consist of all scales $r\ge0$ allowing some perturbation $E$ with
$|E_{ij}|\le rΔ_{ij}$ and $A+E$ singular. If $m$ is the largest absolute real eigenvalue
over all $A^{-1}D_yΔD_z$ with diagonal signs $y,z$, the extended infimum of $S$ is $1/m$.
For $m>0$ this is an attained minimum; for $m=0$, $S$ is empty and the distance is infinite.
Zero weights are allowed, and an empty real spectrum contributes zero to the maximum.

Source: D. Hartman and M. Hladík, *Regularity radius: Properties, approximation and a not a
priori exponential algorithm*, Electronic Journal of Linear Algebra 33 (2018), 122–136,
[DOI](https://doi.org/10.13001/1081-3810.3749), read in
[arXiv:1806.09988v1, (4), pp. 2–3](https://arxiv.org/pdf/1806.09988v1#page=2).
The authors state the formula there, crediting Poljak and Rohn [18] (not read). We derive
it via row interpolation and a singular perturbation from a maximizing real eigenvalue.
For an empty index type the same formula gives infinity: no perturbation is singular. -/
public theorem poljak_rohn (A Δ : Matrix ι ι ℝ) (hA : A.det ≠ 0) (hΔ : ∀ i j, 0 ≤ Δ i j) :
    let m := maxSignedRadius A Δ
    let scales := {r : ℝ | 0 ≤ r ∧ ∃ E : Matrix ι ι ℝ,
      (∀ i j, |E i j| ≤ r * Δ i j) ∧ (A + E).det = 0}
    sInf (ENNReal.ofReal '' scales) = (ENNReal.ofReal m)⁻¹ ∧
      (m = 0 → scales = ∅) ∧ (0 < m → IsLeast scales m⁻¹) :=
  ⟨formula hA hΔ, radius_cases hA hΔ⟩

end Matrix.WeightedRadius
