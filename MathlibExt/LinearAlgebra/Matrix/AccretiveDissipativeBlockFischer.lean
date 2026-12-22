/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import MathlibExt.LinearAlgebra.Matrix.MinkowskiDeterminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lin's partitioned Fischer inequality for accretive–dissipative matrices

The determinant of a matrix with positive definite Hermitian real and imaginary parts is
controlled by the determinants of two complementary principal blocks. One bound uses the
total dimension; the other uses only the size of the smaller block.
-/

open Complex Finset
open scoped MatrixOrder ComplexOrder

namespace Matrix.AccretiveDissipative

private abbrev Sq (ι : Type*) := Matrix ι ι ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def mix (B C : Sq ι) := B + I • C

private noncomputable abbrev β := Real.sqrt 2

private lemma scalar (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let z := (t : ℂ) + I * (1 - (t : ℂ))
    ‖z‖ ≤ 1 ∧ 1 ≤ β * ‖z‖ := by
  intro z
  have h : ‖z‖ ^ 2 = t ^ 2 + (1 - t) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; ring
  have hβ : β ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')], ?_⟩
  have hh : (β * ‖z‖) ^ 2 = 2 * (t ^ 2+(1 - t) ^ 2) := by rw [mul_pow, hβ, h]
  nlinarith [sq_nonneg (2 * t-1), show 0 ≤ β * ‖z‖ by positivity]

private lemma normalized {P Q : Sq ι} (hp : P.PosSemidef) (hq : Q.PosSemidef) (sum : P + Q = 1) :
    ‖(mix P Q).det‖ ≤ 1 ∧ 1 ≤ β ^ (Fintype.card ι) * ‖(mix P Q).det‖ := by
  let U := hp.isHermitian.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ (Sq ι) U
  let t := hp.isHermitian.eigenvalues
  let D : Sq ι := diagonal (fun i ↦ (t i : ℂ))
  have hD : F D = P := hp.isHermitian.spectral_theorem.symm
  have hQ : F (1 - D) = Q := by rw [map_sub, map_one, hD, ← sum]; abel
  have hs : (1 - D).PosSemidef := by
    rw [← hQ] at hq
    have hu : IsUnit (U : Sq ι) := Unitary.isUnit_coe
    exact (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu).mp hq
  have ht (i : ι) : t i ≤ 1 := by
    have e := hs.diag_nonneg (i := i)
    have hh : (t i : ℂ) ≤ (1 : ℂ) := by simpa [D, sub_nonneg] using e
    exact (Complex.real_le_real (x := t i) (y := 1)).mp hh
  let z := fun i ↦ (t i : ℂ) + I * (1 - (t i : ℂ))
  have hd : mix P Q = F (diagonal z) := by
    rw [← hD, ← hQ, mix, ← map_smul, ← map_add]; congr 1
    ext i j; by_cases he : i = j <;> simp [D, z, he]
  have hU : (U : Sq ι).det * (star (U : Sq ι)).det = 1 := by
    rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
  have hdet : ‖(mix P Q).det‖ = ∏ i, ‖z i‖ := by
    rw [hd]; change ‖((U : Sq ι) * diagonal z * star (U : Sq ι)).det‖ = _
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_right_comm, hU, one_mul, norm_prod]
  rw [hdet]
  have h (i : ι) := scalar (t i) (hp.eigenvalues_nonneg i) (ht i)
  refine ⟨?_, ?_⟩
  · simpa using Finset.prod_le_prod₀ (s := univ) (g := fun _ : ι ↦ (1 : ℝ))
      (fun i _ ↦ norm_nonneg (z i)) (fun i _ ↦ (h i).1)
  · simpa [Finset.prod_mul_distrib] using
      (Finset.prod_le_prod₀ (s := univ) (f := fun _ : ι ↦ (1 : ℝ)) (g := fun i ↦ β * ‖z i‖)
      (by simp) (fun i _ ↦ (h i).2))

-- Normalize the positive pair by the square root of its sum.

private theorem compare (B C : Sq ι) (hb : B.PosDef) (hc : C.PosDef) :
    ‖(mix B C).det‖ ≤ ‖(B + C).det‖ ∧ ‖(B + C).det‖ ≤ β ^ (Fintype.card ι) * ‖(mix B C).det‖ := by
  let H := B + C
  have hh : H.PosDef := hb.add hc
  let S := CFC.sqrt H
  have hs : S * S = H := CFC.sqrt_mul_sqrt_self H (ha := hh.posSemidef.nonneg)
  have hU : IsUnit S.det := by
    have h := (Matrix.isUnit_iff_isUnit_det H).mp hh.isUnit
    rw [← hs, Matrix.det_mul] at h; exact isUnit_of_mul_isUnit_left h
  have hR := Matrix.mul_nonsing_inv S hU
  have hL := Matrix.nonsing_inv_mul S hU
  have hHerm : S⁻¹ᴴ = S⁻¹ := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian.inv
  let P := S⁻¹ * B * S⁻¹
  let Q := S⁻¹ * C * S⁻¹
  have hp : P.PosSemidef := by
    simpa only [hHerm] using hb.posSemidef.mul_mul_conjTranspose_same S⁻¹
  have hq : Q.PosSemidef := by
    simpa only [hHerm] using hc.posSemidef.mul_mul_conjTranspose_same S⁻¹
  have hsum : P + Q = 1 := by
    change S⁻¹ * B * S⁻¹ + S⁻¹ * C * S⁻¹ = _
    rw [← Matrix.add_mul, ← Matrix.mul_add, show B + C = S * S from hs.symm]
    simp only [← Matrix.mul_assoc, hL, Matrix.one_mul, hR]
  have hM : mix B C = S * (mix P Q) * S := by
    simp only [P, Q, mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [← Matrix.mul_assoc, hR, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hL, Matrix.mul_one]
  have hdet : ‖(mix B C).det‖ = ‖H.det‖ * ‖(mix P Q).det‖ := by
    rw [hM, ← hs]; simp only [Matrix.det_mul, norm_mul]; ring
  obtain ⟨h₁, h₂⟩ := normalized hp hq hsum
  change ‖(mix B C).det‖ ≤ ‖H.det‖ ∧ _
  rw [hdet]; exact ⟨mul_le_of_le_one_right (norm_nonneg _) h₁,
    by simpa [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left h₂ (norm_nonneg H.det)⟩

private def form (A : Sq ι) (x y : ι → ℂ) := star x ⬝ᵥ (A *ᵥ y)

private abbrev energy (A : Sq ι) (x : ι → ℂ) := (form A x x).re
omit [DecidableEq ι] in
private lemma cs {A : Sq ι} (hA : A.PosSemidef) (x y : ι → ℂ) :
    ‖form A x y‖ ≤ Real.sqrt (energy A x) * Real.sqrt (energy A y) := by
  let _ := A.toSeminormedAddCommGroup hA
  let _ := A.toInnerProductSpace hA
  have he := @norm_inner_le_norm ℂ _ _ _ _ x y
  have hi (s t : ι → ℂ) : inner ℂ s t = form A s t := dotProduct_comm _ _
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) x, norm_eq_sqrt_re_inner (𝕜 := ℂ) y,
    hi x y, hi x x, hi y y] at he
  exact he

omit [DecidableEq ι] in
private lemma mix_form (B C : Sq ι) (x y : ι → ℂ) :
    form (mix B C) x y = form B x y + I * form C x y := by
  simp only [form, mix, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

omit [DecidableEq ι] in
private lemma energy_estimate {B C : Sq ι} (hb : B.PosSemidef) (hc : C.PosSemidef) (u z : ι → ℂ)
    (he : form (mix B C) z z = form (mix B C) u z) :
    energy B z + energy C z ≤ 2 * (energy B u + energy C u) := by
  let a := energy B u
  let b := energy C u
  let c := energy B z
  let d := energy C z
  have ha : 0 ≤ a := hb.re_dotProduct_nonneg u
  have hh : 0 ≤ b := hc.re_dotProduct_nonneg u
  have hcc : 0 ≤ c := hb.re_dotProduct_nonneg z
  have hd : 0 ≤ d := hc.re_dotProduct_nonneg z
  have rz : form B z z = (c : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (hb.dotProduct_mulVec_nonneg z)
  have iz : form C z z = (d : ℂ) :=
    Complex.eq_re_of_ofReal_le (r := 0) (hc.dotProduct_mulVec_nonneg z)
  let M := form (mix B C) z z
  have normsq : ‖M‖ ^ 2 = c ^ 2 + d ^ 2 := by
    have hm : M = (c : ℂ) + I * (d : ℂ) := by dsimp only [M]; rw [mix_form, rz, iz]
    rw [hm, Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have up : ‖M‖ ≤ Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d := by
    change ‖form (mix B C) z z‖ ≤ _
    rw [he, mix_form]
    apply (norm_add_le ..).trans
    simp only [norm_mul, Complex.norm_I, one_mul]
    exact add_le_add (cs hb u z) (cs hc u z)
  have hs := pow_le_pow_left₀ (norm_nonneg M) up 2
  have ident : (Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d) ^ 2 +
      (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c) ^ 2 = (a + b)*(c + d) := by
    calc _ = ((Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2) *
               ((Real.sqrt c) ^ 2 + (Real.sqrt d) ^ 2) := by ring
         _ = _ := by rw [Real.sq_sqrt ha, Real.sq_sqrt hh, Real.sq_sqrt hcc, Real.sq_sqrt hd]
  change c + d ≤ 2 * (a + b)
  by_contra! h
  nlinarith [mul_pos (by linarith : 0 < c + d) (sub_pos.mpr h), sq_nonneg (c-d),
    sq_nonneg (Real.sqrt a * Real.sqrt d - Real.sqrt b * Real.sqrt c)]

private lemma det_mono {A B : Sq ι} (ha : A.PosSemidef) (hd : (B - A).PosSemidef) :
    ‖A.det‖ ≤ ‖B.det‖ := by
  have hb : B.PosSemidef := by simpa only [sub_add_cancel] using hd.add ha
  rw [← Complex.re_eq_norm.mpr ha.det_nonneg, ← Complex.re_eq_norm.mpr hb.det_nonneg]
  let e := (Fintype.equivFin ι).symm
  have he := (hd.submatrix e).det_le_det_add (ha.submatrix e)
  have heq : (B - A).submatrix e e + A.submatrix e e = B.submatrix e e := by
    ext i j; exact sub_add_cancel _ _
  simpa only [heq, det_submatrix_equiv_self] using he

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

private noncomputable abbrev schur (A : Sq (a ⊕ b)) :=
  A.toBlocks₂₂ - A.toBlocks₂₁ * A.toBlocks₁₁⁻¹ * A.toBlocks₁₂

private def vert (X : Matrix a b ℂ) (Y : Sq b) : Matrix (a ⊕ b) b ℂ :=
  fun i j ↦ Sum.elim (fun u ↦ X u j) (fun v ↦ Y v j) i

private def liftM (X : Matrix a b ℂ) : Matrix (a ⊕ b) b ℂ := vert X 1
omit [Fintype a] [DecidableEq a] in
private lemma liftVec (X : Matrix a b ℂ) (v : b → ℂ) :
    liftM X *ᵥ v = Sum.elim (X *ᵥ v) v := by
  ext (i | i)
  · rfl
  · exact congrFun (one_mulVec v) i
omit [Fintype a] [DecidableEq a] in
private lemma lift_inj (X : Matrix a b ℂ) : Function.Injective (liftM X).mulVec := by
  intro u v he
  rw [liftVec, liftVec] at he
  exact funext fun i ↦ congrFun he (.inr i)
omit [DecidableEq a] in
private lemma blocks_lift (A : Sq (a ⊕ b)) (X : Matrix a b ℂ) :
    A * liftM X = vert (A.toBlocks₁₁ * X + A.toBlocks₁₂) (A.toBlocks₂₁ * X + A.toBlocks₂₂) := by
  ext (i | i) j <;> rw [Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simp [liftM, vert, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply,
      Matrix.one_apply, mul_ite, Matrix.add_apply]

private noncomputable abbrev elimM (A : Sq (a ⊕ b)) := -(A.toBlocks₁₁⁻¹ * A.toBlocks₁₂)

private lemma top_zero (A : Sq (a ⊕ b)) (ha : IsUnit A.toBlocks₁₁.det) :
    A * liftM (elimM A) = vert 0 (schur A) := by
  have h₁ : A.toBlocks₁₁ * elimM A + A.toBlocks₁₂ = 0 := by
    simp [elimM, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ha]
  have h₂ : A.toBlocks₂₁ * elimM A + A.toBlocks₂₂ = schur A := by
    simp [elimM, schur, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  rw [blocks_lift, h₁, h₂]

private lemma compress (A : Sq (a ⊕ b)) (ha : IsUnit A.toBlocks₁₁.det) :
    (liftM (elimM A))ᴴ * A * (liftM (elimM A)) = schur A := by
  rw [Matrix.mul_assoc, top_zero A ha]; ext i j
  rw [Matrix.mul_apply]; simp [Fintype.sum_sum_type, liftM, vert,
    Matrix.conjTranspose_apply, Matrix.one_apply, ite_mul]

private lemma schur_det (A : Sq (a ⊕ b)) (ha : IsUnit A.toBlocks₁₁.det) :
    A.det = A.toBlocks₁₁.det * (schur A).det := by
  let _ := A.toBlocks₁₁.invertibleOfIsUnitDet ha
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

-- Fischer for a complex Hermitian positive definite matrix.

private lemma fischer {H : Sq (a ⊕ b)} (hh : H.PosDef) :
    ‖H.det‖ ≤ ‖H.toBlocks₁₁.det‖ * ‖H.toBlocks₂₂.det‖ := by
  have h₁ : H.toBlocks₁₁.PosDef := hh.submatrix Sum.inl_injective
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h₁.isUnit
  have hS := hh.conjTranspose_mul_mul_same (lift_inj (elimM H))
  rw [compress H hu] at hS
  have he : H.toBlocks₁₂ᴴ = H.toBlocks₂₁ := Matrix.ext fun i j ↦ hh.isHermitian.apply _ _
  have hd := h₁.inv.posSemidef.conjTranspose_mul_mul_same H.toBlocks₁₂
  rw [he] at hd
  rw [schur_det H hu, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact det_mono hS.posSemidef (by simpa only [schur, sub_sub_cancel] using hd)

omit [DecidableEq ι] in
private lemma pull {κ : Type*} [Fintype κ] (A : Sq ι) (W : Matrix ι κ ℂ) (v : κ → ℂ) :
    form (Wᴴ * A * W) v v = form A (W *ᵥ v) (W *ᵥ v) := by
  simp only [form, star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
omit [DecidableEq a] [DecidableEq b] in
private lemma right_form (A : Sq (a ⊕ b)) (v : b → ℂ) :
    form A (Sum.elim (0 : a → ℂ) v) (Sum.elim 0 v) = form A.toBlocks₂₂ v v := by
  simp [form, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, toBlocks₂₂]

private lemma station (A : Sq (a ⊕ b)) (ha : IsUnit A.toBlocks₁₁.det) (v : b → ℂ) :
    let z := liftM (elimM A) *ᵥ v
    form A z z = form A (Sum.elim (0 : a → ℂ) v) z := by
  intro z
  have he : A *ᵥ z = Sum.elim (0 : a → ℂ) (schur A *ᵥ v) := by
    dsimp only [z]; rw [mulVec_mulVec, top_zero A ha]; ext (i | i)
    · simp [Matrix.mulVec, dotProduct, vert]
    · rfl
  unfold form; rw [he]; simp [z, liftVec, dotProduct, Fintype.sum_sum_type]

private lemma small_block {B C : Sq (a ⊕ b)} (hb : B.PosDef) (hc : C.PosDef) :
    let A := mix B C
    ‖A.det‖ ≤ β ^ (3 * Fintype.card b) * (‖A.toBlocks₁₁.det‖ * ‖A.toBlocks₂₂.det‖) := by
  intro A
  have hu : IsUnit A.toBlocks₁₁.det := by
    have h₁ : B.toBlocks₁₁.PosDef := hb.submatrix Sum.inl_injective
    have h₂ : C.toBlocks₁₁.PosDef := hc.submatrix Sum.inl_injective
    apply isUnit_iff_ne_zero.mpr; intro hz
    have he := (compare _ _ h₁ h₂).2
    change (mix B.toBlocks₁₁ C.toBlocks₁₁).det = 0 at hz
    rw [hz, norm_zero, mul_zero] at he
    have hne := ((Matrix.isUnit_iff_isUnit_det _).mp (h₁.add h₂).isUnit).ne_zero
    exact (norm_pos_iff.mpr hne).not_ge he
  let W := liftM (elimM A)
  let R := Wᴴ * B * W
  let Q := Wᴴ * C * W
  have hr : R.PosDef := hb.conjTranspose_mul_mul_same (lift_inj _)
  have hq : Q.PosDef := hc.conjTranspose_mul_mul_same (lift_inj _)
  have hsum : mix R Q = schur A := by
    rw [← compress A hu]
    simp only [A, W, R, Q, mix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  let H := B.toBlocks₂₂ + C.toBlocks₂₂
  have hH : H.PosDef := (hb.submatrix Sum.inr_injective).add (hc.submatrix Sum.inr_injective)
  have hd : ((2 : ℂ) • H - (R + Q)).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (hH.isHermitian.smul (by simp)).sub (hr.isHermitian.add hq.isHermitian)
    intro v
    let z := W *ᵥ v
    let u := Sum.elim (0 : a → ℂ) v
    have e := energy_estimate hb.posSemidef hc.posSemidef u z (station A hu v)
    have eB := right_form B v
    have eC := right_form C v
    have eR := pull B W v
    have eQ := pull C W v
    change form _ v v ≥ 0
    simp only [form, sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_add, smul_eq_mul, H]
    change 0 ≤ 2 * (form B.toBlocks₂₂ v v + form C.toBlocks₂₂ v v) - (form R v v + form Q v v)
    apply sub_nonneg.mpr
    have hreal {T : Sq b} (h : T.PosSemidef) : form T v v = ((energy T v):ℂ) :=
      Complex.eq_re_of_ofReal_le (r := 0) (h.dotProduct_mulVec_nonneg v)
    rw [hreal hr.posSemidef, hreal hq.posSemidef,
      hreal (T := B.toBlocks₂₂) (hb.posSemidef.submatrix Sum.inr),
      hreal (T := C.toBlocks₂₂) (hc.posSemidef.submatrix Sum.inr)]
    norm_cast
    simpa only [energy, z, ← eR, ← eQ, u, eB, eC, R, Q] using e
  have hd' := det_mono (hr.add hq).posSemidef hd
  have hn : ‖((2 : ℂ) • H).det‖ = 2 ^ (Fintype.card b) * ‖H.det‖ := by simp
  rw [hn] at hd'
  have hc₂ := (compare _ _ (hb.submatrix Sum.inr_injective) (hc.submatrix Sum.inr_injective)).2
  change ‖H.det‖ ≤ β ^ (Fintype.card b) * ‖A.toBlocks₂₂.det‖ at hc₂
  have poweq : (2 : ℝ)^(Fintype.card b) * β ^ (Fintype.card b) = β ^ (3 * Fintype.card b) := by
    rw [pow_mul, ← mul_pow]; congr 1; rw [pow_succ β 2, Real.sq_sqrt (by norm_num)]
  rw [schur_det A hu, norm_mul, ← hsum]
  calc _ ≤ ‖A.toBlocks₁₁.det‖ * (2 ^ (Fintype.card b) * ‖H.det‖) := by
          gcongr; exact (compare R Q hr hq).1.trans hd'
       _ ≤ ‖A.toBlocks₁₁.det‖ *
           (2 ^ (Fintype.card b) * (β ^ (Fintype.card b) * ‖A.toBlocks₂₂.det‖)) := by gcongr
       _ = _ := by rw [← poweq]; ring

private lemma total_size {B C : Sq (a ⊕ b)} (hb : B.PosDef) (hc : C.PosDef) :
    let A := mix B C
    ‖A.det‖ ≤ β ^ (Fintype.card a + Fintype.card b) *
      (‖A.toBlocks₁₁.det‖ * ‖A.toBlocks₂₂.det‖) := by
  intro A
  have hB₁ : B.toBlocks₁₁.PosDef := hb.submatrix Sum.inl_injective
  have hC₁ : C.toBlocks₁₁.PosDef := hc.submatrix Sum.inl_injective
  have hB₂ : B.toBlocks₂₂.PosDef := hb.submatrix Sum.inr_injective
  have hC₂ : C.toBlocks₂₂.PosDef := hc.submatrix Sum.inr_injective
  have h₁ := (compare _ _ hB₁ hC₁).2
  have h₂ := (compare _ _ hB₂ hC₂).2
  have bound := (compare B C hb hc).1.trans (fischer (hb.add hc))
  change ‖A.det‖ ≤ ‖(B.toBlocks₁₁ + C.toBlocks₁₁).det‖ *
    ‖(B.toBlocks₂₂ + C.toBlocks₂₂).det‖ at bound
  apply bound.trans
  rw [pow_add, mul_mul_mul_comm]; exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)

/-- **Fischer's block determinant bound for accretive–dissipative matrices.**

Let $B,C$ be positive definite Hermitian matrices over $\mathbb C$, and put $A=B+iC$. For a
partition into two principal blocks of sizes $k$ and $l$, with $m=\min(k,l)$, one has
$$|\det A|\le (\sqrt{2})^{\min(k+l,3m)}\,|\det A_{11}|\,|\det A_{22}|.$$
No commutation hypothesis on $B$ and $C$ is needed.

Source: M. Lin, *Fischer type determinantal inequalities for accretive-dissipative matrices*,
Linear Algebra and its Applications 438 (2013), no. 6, 2808–2812,
[DOI](https://doi.org/10.1016/j.laa.2012.11.016), read in
[arXiv:1209.4949v2](https://arxiv.org/pdf/1209.4949v2#page=2), Theorem 2, (1.5), p. 2,
Lemma 6, pp. 2–3, and Theorems 7–8, pp. 3–4, for positive block sizes. The cases with an
empty principal block are proved here. -/
public theorem block_det_le {k l : ℕ} (B C : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) ℂ)
    (hb : B.PosDef) (hc : C.PosDef) :
    let A := B + I • C
    ‖A.det‖ ≤ (Real.sqrt 2) ^ min (k + l) (3 * min k l) *
      (‖A.toBlocks₁₁.det‖ * ‖A.toBlocks₂₂.det‖) := by
  intro A
  let e := Equiv.sumComm (Fin l) (Fin k)
  have h := small_block (hb.submatrix e.injective) (hc.submatrix e.injective)
  change ‖(A.submatrix e e).det‖ ≤ _ at h
  rw [det_submatrix_equiv_self] at h
  change ‖A.det‖ ≤ β ^ (3 * Fintype.card (Fin k)) * (‖A.toBlocks₂₂.det‖ * ‖A.toBlocks₁₁.det‖) at h
  rw [Fintype.card_fin, mul_comm ‖A.toBlocks₂₂.det‖] at h
  have he := small_block hb hc
  have hf := total_size hb hc
  simp only [Fintype.card_fin] at he hf
  rcases min_choice (k + l) (3 * min k l) with e₁ | e₁
  · rw [e₁]; exact hf
  · rw [e₁]; rcases min_choice k l with e₂ | e₂ <;> rw [e₂] <;> assumption

end Matrix.AccretiveDissipative
