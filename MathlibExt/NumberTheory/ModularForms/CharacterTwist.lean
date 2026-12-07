/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The twist of a cusp form by a primitive Dirichlet character

For a cusp form `f` and a primitive Dirichlet character `χ` modulo `D`, the function
`f ⊗ χ = g(χ̄)⁻¹ ∑_{u mod D} χ̄(u) f|[[1, u/D], [0, 1]]` is holomorphic, vanishes at every cusp,
and has `q`-expansion `∑ χ(n) a_n(f) qⁿ` (`CuspForm.twistFun_properties`).
-/

@[expose] public section

open UpperHalfPlane Matrix CongruenceSubgroup
open scoped Manifold Pointwise

namespace CuspForm

variable {D : ℕ} [NeZero D]

/-- **Translation by a rational.** The translation `z ↦ z + q` of the upper half-plane, as the
matrix `[[1, q], [0, 1]]` of `GL(2, ℝ)`: the image in `GL(2, ℝ)` of Mathlib's
`GeneralLinearGroup.upperRightHom q ∈ GL(2, ℚ)`. -/
noncomputable def twistTranslate (q : ℚ) : GL (Fin 2) ℝ :=
  GeneralLinearGroup.map (Rat.castHom ℝ) (GeneralLinearGroup.upperRightHom q)

/-- **Twist by a Dirichlet character.** For a Dirichlet character `χ` modulo `D`, the function
`g(χ̄)⁻¹ ∑_{u mod D} χ̄(u) f|_k [[1, u/D], [0, 1]]`, with `g(χ̄)` the Gauss sum of `χ̄ = χ⁻¹` for
the standard additive character. For primitive `χ` it is the twist `f ⊗ χ` of `f` by `χ`, with
coefficients `χ(n) a_n(f)` (`CuspForm.twistFun_properties`). For imprimitive `χ` the Gauss sum
can vanish, and then, as `0⁻¹ = 0`, the function is `0`: for the trivial character `χ₀` modulo
`4`, `twistFun 12 Δ χ₀ = 0`. -/
noncomputable def twistFun {F : Type*} [FunLike F ℍ ℂ] (k : ℤ) (f : F)
    (χ : DirichletCharacter ℂ D) : ℍ → ℂ :=
  (gaussSum χ⁻¹ ZMod.stdAddChar)⁻¹ •
    ∑ u : ZMod D, χ⁻¹ u • SlashAction.map k (twistTranslate ((u.val : ℚ) / D)) ⇑f

lemma twistTranslate_val (q : ℚ) :
    ((twistTranslate q : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, (q : ℝ); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [twistTranslate, GeneralLinearGroup.upperRightHom_apply]

lemma slash_twistTranslate (k : ℤ) (f : ℍ → ℂ) (q : ℚ) (z : ℍ) :
    SlashAction.map k (twistTranslate q) f z = f ((q : ℝ) +ᵥ z) := by
  have hdet : (GeneralLinearGroup.det (twistTranslate q) : ℝ) = 1 := by
    rw [GeneralLinearGroup.val_det_apply, twistTranslate_val]; simp
  have hden : denom (twistTranslate q) (z : ℂ) = 1 := by
    simp [denom, twistTranslate_val]
  have hsmul : twistTranslate q • z = (q : ℝ) +ᵥ z := by
    ext
    rw [UpperHalfPlane.coe_smul, coe_vadd]
    simp [σ, hdet, num, denom, twistTranslate_val]
    ring
  rw [ModularForm.slash_def]
  simp [hdet, hden, hsmul, σ]

-- `(twistTranslate q)⁻¹` comes from `GL(2, ℚ)`.
lemma twistTranslate_inv (q : ℚ) :
    (twistTranslate q)⁻¹ =
      GeneralLinearGroup.map (Rat.castHom ℝ) (GeneralLinearGroup.upperRightHom q)⁻¹ := by
  rw [twistTranslate, map_inv]

-- A translate `f|_k T_q` of a cusp form for an arithmetic group vanishes at every cusp of
-- `SL(2, ℤ)`.
lemma isZeroAt_slash_twistTranslate {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (q : ℚ) {c : OnePoint ℝ}
    (hc : IsCusp c (SpecialLinearGroup.mapGL (R := ℤ) ℝ).range) :
    c.IsZeroAt (SlashAction.map k (twistTranslate q) ⇑f) k := by
  have : (ConjAct.toConjAct (twistTranslate q)⁻¹ • Γ).IsArithmetic := by
    rw [twistTranslate_inv]; exact Subgroup.IsArithmetic.conj Γ _
  have h := (CuspForm.translate f (twistTranslate q)).zero_at_cusps'
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).2 hc)
  rwa [← CuspForm.coe_translate]

end CuspForm

-- Vanishing at a cusp is preserved by scalar multiples.
theorem OnePoint.IsZeroAt.const_smul {c : OnePoint ℝ} {g : ℍ → ℂ} {k : ℤ} (a : ℂ)
    (hg : c.IsZeroAt g k) : c.IsZeroAt (a • g) k := by
  intro h hh
  rw [ModularForm.smul_slash]
  exact (hg h hh).smul _

-- Vanishing at a cusp is preserved by finite sums.
theorem OnePoint.IsZeroAt.sum {ι : Type*} {s : Finset ι} {c : OnePoint ℝ} {g : ι → ℍ → ℂ}
    {k : ℤ} (hg : ∀ i ∈ s, c.IsZeroAt (g i) k) : c.IsZeroAt (∑ i ∈ s, g i) k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h _
    rw [Finset.sum_empty, SlashAction.zero_slash]
    exact Filter.zero_zeroAtFilter _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

namespace CuspForm

variable {D : ℕ} [NeZero D]

lemma twistFun_isZeroAt {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (χ : DirichletCharacter ℂ D)
    {c : OnePoint ℝ} (hc : IsCusp c (SpecialLinearGroup.mapGL (R := ℤ) ℝ).range) :
    c.IsZeroAt (twistFun k f χ) k :=
  OnePoint.IsZeroAt.const_smul _ (OnePoint.IsZeroAt.sum fun _ _ =>
    OnePoint.IsZeroAt.const_smul _ (isZeroAt_slash_twistTranslate f _ hc))

lemma twistFun_mdifferentiable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (χ : DirichletCharacter ℂ D) :
    MDiff (twistFun k f χ) := by
  have hT : ∀ u : ZMod D,
      MDiff (χ⁻¹ u • SlashAction.map k (twistTranslate ((u.val : ℚ) / D)) ⇑f) :=
    fun u => by
      rw [← CuspForm.coe_translate]
      exact (CuspForm.translate f _).holo'.const_smul _
  exact (MDifferentiable.sum fun u _ => hT u).const_smul _

-- The `q`-parameter of a translate.
private lemma qParam_vadd (x : ℝ) (z : ℍ) (m : ℕ) :
    Function.Periodic.qParam 1 ((x +ᵥ z : ℍ) : ℂ) ^ m =
      Complex.exp (2 * Real.pi * Complex.I * x) ^ m * Function.Periodic.qParam 1 z ^ m := by
  rw [← mul_pow, coe_vadd, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
  congr 2
  push_cast
  ring

-- The additive character at `m u` is the `m`-th power of `e(u/D)`.
private lemma stdAddChar_natCast_mul (m : ℕ) (u : ZMod D) :
    ZMod.stdAddChar ((m : ZMod D) * u) =
      Complex.exp (2 * Real.pi * Complex.I * (((u.val : ℚ) / D : ℚ) : ℝ)) ^ m := by
  rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 2
  push_cast
  ring

-- The `q`-series of the twist: its coefficients are `χ(n) a_n`.
theorem twistFun_hasSum {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) (z : ℍ) :
    HasSum (fun n : ℕ => (χ n * (qExpansion 1 f).coeff n) • Function.Periodic.qParam 1 z ^ n)
      (twistFun k f χ z) := by
  set g := gaussSum χ⁻¹ ZMod.stdAddChar with hg
  have hg0 : g ≠ 0 := by
    intro h0
    have := DirichletCharacter.norm_gaussSum_stdAddChar hχ.inv
    rw [← hg, h0, norm_zero] at this
    have hD : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
    exact (Real.sqrt_pos.2 hD).ne' this.symm
  set a := fun n : ℕ => (qExpansion 1 f).coeff n with ha
  -- each translate
  have hT : ∀ u : ZMod D, HasSum
      (fun n : ℕ => (χ⁻¹ u * ZMod.stdAddChar ((n : ZMod D) * u) * a n) •
      Function.Periodic.qParam 1 z ^ n)
      (χ⁻¹ u * SlashAction.map k (twistTranslate ((u.val : ℚ) / D)) ⇑f z) := by
    intro u
    rw [slash_twistTranslate]
    have h := ModularForm.hasSum_qExpansion f one_pos hΓ
      ((((u.val : ℚ) / D : ℚ) : ℝ) +ᵥ z)
    have h2 := h.mul_left (χ⁻¹ u)
    convert h2 using 1
    funext n
    rw [qParam_vadd, stdAddChar_natCast_mul, smul_eq_mul]
    ring
  have hS := hasSum_sum (s := Finset.univ) fun u _ => hT u
  have hS2 := hS.mul_left g⁻¹
  convert hS2 using 1
  · funext n
    have hgs : ∑ u : ZMod D, χ⁻¹ u * ZMod.stdAddChar ((n : ZMod D) * u) = χ n * g := by
      have := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ.inv (n : ZMod D)
      rw [inv_inv] at this
      rw [← this, gaussSum]
      simp [AddChar.mulShift_apply]
    simp only [smul_eq_mul]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hgs]
    field_simp
    ring
  · simp [twistFun, Finset.mul_sum, smul_eq_mul, hg]

/-- **The twist of a cusp form by a primitive character.** Let `f` be a cusp form of weight `k`
for an arithmetic subgroup `Γ` of `GL(2, ℝ)` with `1 ∈ Γ.strictPeriods`, with `q`-expansion
coefficients `a_n = (qExpansion 1 f).coeff n`, and let `χ` be a primitive Dirichlet character
modulo `D`. Put
$$f \otimes \chi = g(\bar\chi)^{-1} \sum_{u \bmod D} \bar\chi(u)\,
  f\big|_k \begin{pmatrix} 1 & u/D \\ 0 & 1 \end{pmatrix},$$
where `g(χ̄)` is the Gauss sum of `χ̄ = χ⁻¹` for the standard additive character
`u ↦ e^{2πiu/D}` (`twistFun k f χ`). Then `f ⊗ χ` is holomorphic, vanishes at every cusp of
`SL(2, ℤ)`, and `f ⊗ χ = ∑ χ(n) a_n q^n` with `q = e^{2πiz}`.

The cusp conditions hold because each translate of `f` is a cusp form for a conjugate of `Γ` by
an element of `GL(2, ℚ)`, again an arithmetic group. The coefficients follow from
`∑_u χ̄(u) e^{2πinu/D} = χ(n) g(χ̄)`, valid for every `n` as `χ` is primitive.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631 (1985), §2.2, p. 313, which states `a_n(f ⊗ χ) = a_n(f) χ(n)` for a newform `f` of
weight `2` and level `N` on `Γ₀(N)` and a quadratic `χ` of conductor `d` with `gcd(N, d²)`
squarefree. The twisting operator and this proof are worked out here. -/
theorem twistFun_properties {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F) (hΓ : (1 : ℝ) ∈ Γ.strictPeriods)
    {χ : DirichletCharacter ℂ D} (hχ : χ.IsPrimitive) :
    MDiff (twistFun k f χ) ∧
      (∀ c : OnePoint ℝ, IsCusp c (SpecialLinearGroup.mapGL (R := ℤ) ℝ).range →
        c.IsZeroAt (twistFun k f χ) k) ∧
      ∀ z : ℍ, HasSum
        (fun n : ℕ => (χ n * (qExpansion 1 f).coeff n) • Function.Periodic.qParam 1 z ^ n)
        (twistFun k f χ z) :=
  ⟨twistFun_mdifferentiable f χ, fun _ hc => twistFun_isZeroAt f χ hc,
    twistFun_hasSum f hΓ hχ⟩

end CuspForm
