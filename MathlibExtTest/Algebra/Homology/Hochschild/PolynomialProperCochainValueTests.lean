/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.PositiveAlgebraCochainKernel
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Data.Fintype.Perm
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Polynomial cochains detect a proper shuffle relation

Over ℚ[t], the signed degree-two relation is 1⊗t−t⊗1. The cochain obtained from
(a,b) ↦ a(0)b(1) has value 1 on this relation and its A-linear relation restriction is
nonzero. Multiplication kills the relation and descends; the descended cochain has value
t² on the quotient class of t⊗(1⊗t).
-/

@[expose] public section
noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.Symmetric
open AlgebraicTopology.EilenbergZilber
open scoped TensorProduct BigOperators

namespace PolynomialProperCochainValueTests

private abbrev A := Polynomial ℚ
private abbrev X : A := Polynomial.X
private abbrev tuple (a b : A) : Fin 2 → A := Fin.cons a (fun _ : Fin 1 => b)
private abbrev word (a b : A) := PiTensorProduct.tprod ℚ (tuple a b)
private abbrev τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem mono_singleton {T : Type*} [Preorder T] (f : Fin 1 → T) : StrictMono f := by
  intro i j hij
  have h : i = j := Subsingleton.elim _ _
  subst j
  exact (lt_irrefl i hij).elim

private def shufflePermEquiv : Shuffle 1 1 ≃ Equiv.Perm (Fin 2) where
  toFun s := s.perm
  invFun σ := ⟨σ, ⟨mono_singleton _, mono_singleton _⟩⟩
  left_inv s := Shuffle.ext rfl
  right_inv σ := rfl

private theorem identity_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ τ := by
  intro h
  have hv := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  have h01 : (0 : Fin 2) = 1 := by simpa [τ] using hv
  exact (by decide : (0 : Fin 2) ≠ 1) h01

private theorem permutations_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  norm_num [Fintype.card_perm, identity_ne_swap]

private theorem shuffle_two (a b : A) :
    (∑ s : Shuffle 1 1, shuffleSignZ s • PiTensorProduct.tprod ℚ
      (fun j => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) (s.perm.symm j))) =
      word a b - word b a := by
  classical
  have he := shufflePermEquiv.sum_comp (fun σ : Equiv.Perm (Fin 2) =>
    (((σ.sign : ℤˣ) : ℤ)) • PiTensorProduct.tprod ℚ
      (fun j => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) (σ.symm j)))
  change (∑ s : Shuffle 1 1, shuffleSignZ s • PiTensorProduct.tprod ℚ
    (fun j => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) (s.perm.symm j))) = _ at he
  rw [he, permutations_two, Finset.sum_pair identity_ne_swap]
  have hσ : τ.sign = (-1 : ℤˣ) := Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)
  have hσZ : ((τ.sign : ℤˣ) : ℤ) = -1 := by rw [hσ]; rfl
  have hi : (fun j : Fin 2 => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
      ((1 : Equiv.Perm (Fin 2)).symm j)) = tuple a b := by
    funext j
    fin_cases j <;> rfl
  have ht : (fun j : Fin 2 => Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
      (τ.symm j)) = tuple b a := by
    funext j
    fin_cases j <;> simp [τ, Equiv.swap_apply_def, tuple]
  rw [hi, ht, hσZ]
  simp only [Equiv.Perm.sign_one, Units.val_one, one_smul,
    neg_one_smul, word, sub_eq_add_neg]

private def phi : TensorPower ℚ 2 A →ₗ[ℚ] A :=
  (_root_.Algebra.linearMap ℚ A).comp
    (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
      (fun i : Fin 2 => if i = 0 then Polynomial.leval 0 else Polynomial.leval 1)))

private theorem phi_word (a b : A) : phi (word a b) = Polynomial.C (a.eval 0 * b.eval 1) := by
  change Polynomial.C ((PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
      (fun i : Fin 2 => if i = 0 then Polynomial.leval 0 else Polynomial.leval 1)))
        (PiTensorProduct.tprod ℚ (tuple a b))) = _
  simp only [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, tuple, Fin.cons_zero, Fin.cons_one,
    if_true, if_neg (by decide : (1 : Fin 2) ≠ 0), Polynomial.leval_apply]

private theorem phi_relation : phi (word 1 X - word X 1) = 1 := by
  rw [map_sub, phi_word, phi_word]
  simp [X]

example : phi (word 1 X - word X 1) = 1 := phi_relation

example : phi ∉ properAlgebraCochains ℚ A A 2 := by
  intro h
  have hz := (mem_properAlgebraCochains_iff ℚ A A 2 phi).1 h
    1 1 rfl (by decide) (by decide) (fun _ : Fin 1 => (1 : A)) (fun _ : Fin 1 => X)
  rw [TensorPower.cast_refl, shuffle_two, phi_relation] at hz
  exact one_ne_zero hz

private def multiply : TensorPower ℚ 2 A →ₗ[ℚ] A :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℚ (Fin 2) A)

private theorem multiply_word (a b : A) : multiply (word a b) = a * b := by
  simp only [multiply, word, tuple, PiTensorProduct.lift.tprod,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one]

private theorem multiply_proper : multiply ∈ properAlgebraCochains ℚ A A 2 := by
  apply (mem_properAlgebraCochains_iff ℚ A A 2 multiply).2
  intro p q h hp hq a b
  have hp1 : p = 1 := by omega
  have hq1 : q = 1 := by omega
  subst p
  subst q
  have ha : a = fun _ : Fin 1 => a 0 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hb : b = fun _ : Fin 1 => b 0 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [ha, hb, TensorPower.cast_refl, shuffle_two, map_sub, multiply_word, multiply_word]
  simp [mul_comm]

private def properMultiply : properAlgebraCochains ℚ A A 2 := ⟨multiply, multiply_proper⟩

example : multiply (word 1 X - word X 1) = 0 := by
  rw [map_sub, multiply_word, multiply_word]
  simp

example : (properAlgebraCochainEquiv ℚ A A 2).symm properMultiply
    ((algebraPositiveRelations ℚ A A 2).mkQ (X ⊗ₜ[ℚ] word 1 X)) = X ^ 2 := by
  rw [properAlgebraCochainEquiv_symm_tprod, multiply_word]
  simp [smul_eq_mul, pow_two]

private abbrev relation : A ⊗[ℚ] TensorPower ℚ 2 A :=
  (1 : A) ⊗ₜ[ℚ] (word 1 X - word X 1)

private theorem relation_mem : relation ∈ algebraPositiveRelations ℚ A A 2 := by
  haveI : MonoidalCategoryStruct (ModuleCat ℚ) := ModuleCat.UniverseTensor.tensorStructure (R := ℚ)
  haveI : MonoidalCategory (ModuleCat ℚ) := ModuleCat.UniverseTensor.monoidalCategory (R := ℚ)
  haveI : MonoidalPreadditive (ModuleCat ℚ) := ModuleCat.UniverseTensor.monoidalPreadditive (R := ℚ)
  haveI : MonoidalLinear ℚ (ModuleCat ℚ) := ModuleCat.UniverseTensor.monoidalLinear (R := ℚ)
  let x : (ULift.{0} A ⊗[ℚ] TensorPower ℚ 1 A) ⊗[ℚ]
      (A ⊗[ℚ] TensorPower ℚ 1 A) :=
    ((ULift.up (1 : A)) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (1 : A))) ⊗ₜ[ℚ]
      ((1 : A) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => X))
  have hx := HomologicalComplex.ChainGradedPairing.pairAt_mem_positiveImages
    (pairing ℚ A A) 1 1 2 rfl (by decide) (by decide) x
  have hv : (((pairing ℚ A A).pair 1 1).hom x) = relation := by
    rw [pairing_pair_tprod_as_tmul]
    change ((1 : A) • (1 : A)) ⊗ₜ[ℚ]
      (∑ s : Shuffle 1 1, shuffleSignZ s • PiTensorProduct.tprod ℚ
        (fun j => Fin.append (fun _ : Fin 1 => (1 : A)) (fun _ : Fin 1 => X) (s.perm.symm j))) = _
    rw [one_smul, shuffle_two]
  change (((pairing ℚ A A).pair 1 1).hom x) ∈ algebraPositiveRelations ℚ A A 2 at hx
  exact hv ▸ hx

private def rawPhi : (nativeRawAlgebraCochainComplex ℚ A A).X 2 := ModuleCat.ofHom
  ((ULift.moduleEquiv : ULift.{0} A ≃ₗ[A] A).symm.toLinearMap.comp
    ((phi.liftBaseChange A).comp
      (ULift.moduleEquiv : ULift.{0} (A ⊗[ℚ] TensorPower ℚ 2 A) ≃ₗ[A]
        A ⊗[ℚ] TensorPower ℚ 2 A).toLinearMap))
private def relationPoint : (regularAlgebraRelationsForHom ℚ A).X 2 :=
  ULift.up ⟨relation, relation_mem⟩

private theorem relation_restriction_value :
    (((nativeAlgebraRelationCochainMap ℚ A A).f 2).hom rawPhi).hom relationPoint =
      (ULift.up (1 : A)) := by
  change ULift.up ((phi.liftBaseChange A) relation) = ULift.up (1 : A)
  rw [LinearMap.liftBaseChange_one_tmul, phi_relation]

example : (((nativeAlgebraRelationCochainMap ℚ A A).f 2).hom rawPhi).hom relationPoint =
    ULift.up (1 : A) := relation_restriction_value

private theorem relation_restriction_ne_zero :
    ((nativeAlgebraRelationCochainMap ℚ A A).f 2).hom rawPhi ≠ 0 := by
  intro h
  have hv := congrArg (fun f => f.hom relationPoint) h
  rw [relation_restriction_value] at hv
  change ULift.up (1 : A) = 0 at hv
  exact one_ne_zero (congrArg ULift.down hv)

example : ((nativeAlgebraRelationCochainMap ℚ A A).f 2).hom rawPhi ≠ 0 :=
  relation_restriction_ne_zero

example : ¬ ∃ θ : (nativePositiveAlgebraCochainComplex ℚ A A).X 2,
    ((nativePositiveAlgebraCochainInclusion ℚ A A).f 2).hom θ = rawPhi := by
  rintro ⟨θ, hθ⟩
  have hc := congrArg
    (fun f : nativePositiveAlgebraCochainComplex ℚ A A ⟶ nativeRelationAlgebraCochainComplex ℚ A A =>
      f.f 2) (nativePositiveAlgebraCochainInclusion_relation ℚ A A)
  have hz := ConcreteCategory.congr_hom hc θ
  change ((nativeAlgebraRelationCochainMap ℚ A A).f 2).hom
    (((nativePositiveAlgebraCochainInclusion ℚ A A).f 2).hom θ) = 0 at hz
  rw [hθ] at hz
  exact relation_restriction_ne_zero hz

end PolynomialProperCochainValueTests
