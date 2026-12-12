/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Derivation.SquareZeroVerticalAut
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.DualNumber

open scoped DualNumber

noncomputable section

namespace SquareZeroVerticalAutTest

private abbrev B := Polynomial ℚ
private abbrev A := DualNumber B
private abbrev J := TrivSqZeroExt.kerIdeal B B
private theorem squareZero : J ^ 2 = ⊥ := TrivSqZeroExt.kerIdeal_sq B B
private def x : A := TrivSqZeroExt.inl (Polynomial.X : B)
private def e : A := ε

-- An independently constructed translation of the infinitesimal coefficient by differentiation.
private def translate (c : ℚ) : A →ₐ[ℚ] A where
  toFun z := ⟨z.fst, z.snd + c • z.fst.derivative⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' := by
    intro x y
    apply TrivSqZeroExt.ext
    · rfl
    · change x.snd + y.snd + c • (x.fst + y.fst).derivative =
        (x.snd + c • x.fst.derivative) + (y.snd + c • y.fst.derivative)
      rw [map_add, smul_add]
      abel
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext
    · rfl
    · change x.fst * y.snd + x.snd * y.fst + c • (x.fst * y.fst).derivative =
        x.fst * (y.snd + c • y.fst.derivative) + (x.snd + c • x.fst.derivative) * y.fst
      rw [Polynomial.derivative_mul]
      simp only [Algebra.smul_def]
      ring
  commutes' := by
    intro r
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    ext <;> simp

private theorem translate_fst (c : ℚ) (z : A) : (translate c z).fst = z.fst := rfl
private theorem translate_snd (c : ℚ) (z : A) :
    (translate c z).snd = z.snd + c • z.fst.derivative := rfl

private theorem translate_comp (c : ℚ) : (translate c).comp (translate (-c)) = AlgHom.id ℚ A := by
  apply AlgHom.ext
  intro z
  apply TrivSqZeroExt.ext
  · rfl
  · simp [AlgHom.comp_apply, translate_snd, translate_fst]

private def translation : A ≃ₐ[ℚ] A :=
  AlgEquiv.ofAlgHom (translate 1) (translate (-1)) (translate_comp 1)
    (by simpa only [neg_neg] using translate_comp (-1))

private theorem preservesQuotient (f : A →ₐ[ℚ] A) (h : ∀ z, (f z).fst = z.fst) :
    (Ideal.Quotient.mkₐ ℚ J).comp f = Ideal.Quotient.mkₐ ℚ J := by
  apply AlgHom.ext
  intro z
  change Ideal.Quotient.mk J (f z) = Ideal.Quotient.mk J z
  apply Ideal.Quotient.eq.mpr
  change (f z - z).fst = 0
  simp [h]

private def shift : J.verticalAut ℚ :=
  ⟨translation, (Ideal.mem_verticalAut ℚ J translation).mpr
    ⟨preservesQuotient (translate 1) (fun _ ↦ rfl), by
      intro j
      have hz : j.val.fst = 0 := j.property
      change translate 1 j.val = j.val
      apply TrivSqZeroExt.ext
      · rfl
      · simp [translate_snd, hz]⟩⟩

private def classifier := Ideal.verticalAutDerivationEquiv ℚ J squareZero
private def δ := (classifier shift).toAdd

-- The quotient derivative of the polynomial coordinate is the actual infinitesimal generator.
private theorem δx : (δ (Ideal.Quotient.mk J x)).val = e := by
  rw [δ, classifier, Ideal.verticalAutDerivationEquiv_apply_mk]
  change translate 1 x - x = e
  apply TrivSqZeroExt.ext <;> simp [translate_fst, translate_snd, x, e]

example : ((δ (Ideal.Quotient.mk J x)).val).snd = (1 : B) := by
  rw [δx]
  simp [e]

example : ((classifier.symm (Multiplicative.ofAdd δ)).val x).snd = (1 : B) := by
  rw [classifier, Ideal.verticalAutDerivationEquiv_symm_apply, δx]
  simp [x, e]

example : ((classifier.symm (Multiplicative.ofAdd δ)).val).symm (x + e) = x := by
  apply (classifier.symm (Multiplicative.ofAdd δ)).val.injective
  rw [AlgEquiv.apply_symm_apply]
  rw [classifier, Ideal.verticalAutDerivationEquiv_symm_apply, δx]

-- The quotient action uses the actual representative on the ideal, not a trivial action.
example :
    letI := J.squareZeroQuotientModule squareZero
    ((Ideal.Quotient.mk J x • δ (Ideal.Quotient.mk J x)) : J).val = x * e := by
  rw [Ideal.squareZeroQuotient_mk_smul J squareZero]
  change x * (δ (Ideal.Quotient.mk J x)).val = _
  rw [δx]

-- The native product of two shifts adds their quotient derivations.
example : (((classifier (shift * shift)).toAdd (Ideal.Quotient.mk J x)).val).snd = (2 : B) := by
  rw [map_mul, toAdd_mul]
  change ((δ (Ideal.Quotient.mk J x)).val + (δ (Ideal.Quotient.mk J x)).val).snd = _
  rw [δx]
  simp [e, one_add_one_eq_two]

-- Negating the infinitesimal coefficient fixes the quotient but not the ideal pointwise.
private def signMap : A →ₐ[ℚ] A :=
  (TrivSqZeroExt.map (-(LinearMap.id : B →ₗ[B] B))).restrictScalars ℚ

private theorem signMap_comp : signMap.comp signMap = AlgHom.id ℚ A := by
  apply AlgHom.ext
  intro z
  ext <;> simp [signMap, AlgHom.comp_apply]

private def sign : A ≃ₐ[ℚ] A := AlgEquiv.ofAlgHom signMap signMap signMap_comp signMap_comp

example : (Ideal.Quotient.mkₐ ℚ J).comp sign.toAlgHom = Ideal.Quotient.mkₐ ℚ J :=
  preservesQuotient signMap (fun z ↦ by simp [signMap])

example : sign e = -e := by
  change signMap e = _
  ext <;> simp [signMap, e]

example : sign ∉ J.verticalAut ℚ := by
  intro hs
  have he := ((Ideal.mem_verticalAut ℚ J sign).mp hs).2
    ⟨e, by change e.fst = 0; simp [e]⟩
  have h := congrArg (fun z : A ↦ z.snd) he
  change (signMap e).snd = e.snd at h
  have h' : (-1 : B) = 1 := by simpa [signMap, e] using h
  have := congrArg (Polynomial.eval (0 : ℚ)) h'
  norm_num at this

end SquareZeroVerticalAutTest
