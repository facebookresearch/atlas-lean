/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.DegreeTwoDifferential
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The scalar product rule for the degree-two Lie–Rinehart coboundary

The wedge of a one-form with a two-form is the alternating shuffle product with
coefficient multiplication. It accounts for the three terms where an anchor
acts on the multiplying scalar rather than on the two-form.
-/

public section

noncomputable section

open scoped LieRing TensorProduct

namespace LieRinehartCohomology

private abbrev Slots := Fin 1 ⊕ Fin 2
private abbrev Shuffles := Equiv.Perm.ModSumCongr (Fin 1) (Fin 2)
private abbrev firstSlot : Slots := Sum.inl 0
private abbrev secondSlot : Slots := Sum.inr 0
private abbrev thirdSlot : Slots := Sum.inr 1

private lemma keepsFirst (p : Equiv.Perm Slots)
    (hp : p ∈ (Equiv.Perm.sumCongrHom (Fin 1) (Fin 2)).range) : p firstSlot = firstSlot := by
  rcases hp with ⟨⟨left, right⟩, rfl⟩
  change Sum.inl (left 0) = Sum.inl 0
  exact congrArg Sum.inl (Subsingleton.elim _ _)

private lemma mk_eq_of_first_eq (p q : Equiv.Perm Slots) (h : p firstSlot = q firstSlot) :
    (Quotient.mk'' p : Shuffles) = Quotient.mk'' q := by
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  apply Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
  rintro _ ⟨i, rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  refine ⟨0, ?_⟩
  change firstSlot = p.symm (q firstSlot)
  rw [← h, Equiv.symm_apply_apply]

private def reps : Slots ≃ Shuffles where
  toFun s := Quotient.mk'' (Equiv.swap firstSlot s)
  invFun c := Quotient.liftOn' c (fun p ↦ p firstSlot) fun p q h ↦ by
    rw [QuotientGroup.leftRel_apply] at h
    have he := keepsFirst (p⁻¹ * q) h
    change p.symm (q firstSlot) = firstSlot at he
    exact (p.symm_apply_eq.mp he).symm
  left_inv s := Equiv.swap_apply_left _ _
  right_inv := by
    intro c
    induction c using Quotient.inductionOn' with
    | _ p => exact mk_eq_of_first_eq _ _ (Equiv.swap_apply_left _ _)

section Wedge

variable {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]

private def oneAlt (α : OneCochain A L) : L [⋀^Fin 1]→ₗ[A] A where
  __ := MultilinearMap.ofSubsingleton (RingHom.id A) L A 0 α
  map_eq_zero_of_eq' _ _ _ _ hne := (hne (Subsingleton.elim _ _)).elim

/-- The `1 × 2` wedge uses `AlternatingMap.domCoprod` on the singleton and pair blocks,
then multiplies the tensor factors and orders the inputs by `finSumFinEquiv`. -/
def wedge₁₂ (α : OneCochain A L) (ω : TwoCochain A L) : ThreeCochain A L :=
  (TensorProduct.lid A A).toLinearMap.compAlternatingMap
    (((oneAlt α).domCoprod ω).domDomCongr finSumFinEquiv)

private lemma pair_skew (ω : TwoCochain A L) (x y : L) : ω ![y, x] = -ω ![x, y] := by
  have h := ω.map_swap ![x, y] (i := 0) (j := 1) (by decide)
  have ht : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
    funext i
    fin_cases i <;> rfl
  rw [ht] at h
  exact h

private lemma summand_apply (α : OneCochain A L) (ω : TwoCochain A L)
    (p : Equiv.Perm Slots) (v : Slots → L) :
    AlternatingMap.domCoprod.summand (oneAlt α) ω (Quotient.mk'' p) v =
      Equiv.Perm.sign p • (α (v (p firstSlot)) ⊗ₜ[A] ω ![v (p secondSlot), v (p thirdSlot)]) := by
  rw [AlternatingMap.domCoprod.summand_mk'']
  simp only [smul_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    AlternatingMap.coe_multilinearMap]
  have ht : (fun i : Fin 2 ↦ v (p (Sum.inr i))) = ![v (p secondSlot), v (p thirdSlot)] := by
    funext i
    fin_cases i <;> rfl
  change _ • (α (v (p firstSlot)) ⊗ₜ[A] ω (fun i ↦ v (p (Sum.inr i)))) = _
  rw [ht]

/-- The wedge on `(x,y,z)` is the sum of the three shuffle terms with signs `+, −, +`,
with no factorial or other normalization factor. -/
@[simp] lemma wedge₁₂_apply (α : OneCochain A L) (ω : TwoCochain A L) (x y z : L) :
    wedge₁₂ α ω ![x, y, z] = α x * ω ![y, z] - α y * ω ![x, z] + α z * ω ![x, y] := by
  let v : Slots → L := ![x, y, z] ∘ finSumFinEquiv
  let term : Shuffles → A ⊗[A] A := fun c ↦
    AlternatingMap.domCoprod.summand (oneAlt α) ω c v
  change (TensorProduct.lid A A) ((AlternatingMap.domCoprod (oneAlt α) ω) v) = _
  rw [AlternatingMap.domCoprod_apply, sum_apply]
  change (TensorProduct.lid A A) (∑ c, term c) = _
  rw [← Equiv.sum_comp reps term, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_two]
  change (TensorProduct.lid A A)
    (AlternatingMap.domCoprod.summand (oneAlt α) ω
        (Quotient.mk'' (Equiv.swap firstSlot firstSlot)) v +
      (AlternatingMap.domCoprod.summand (oneAlt α) ω
          (Quotient.mk'' (Equiv.swap firstSlot secondSlot)) v +
        AlternatingMap.domCoprod.summand (oneAlt α) ω
          (Quotient.mk'' (Equiv.swap firstSlot thirdSlot)) v)) = _
  rw [summand_apply, summand_apply, summand_apply]
  have hid : Equiv.swap firstSlot firstSlot = (1 : Equiv.Perm Slots) := Equiv.swap_self _
  have h₂ := Equiv.Perm.sign_swap (by decide : firstSlot ≠ secondSlot)
  have h₃ := Equiv.Perm.sign_swap (by decide : firstSlot ≠ thirdSlot)
  rw [hid, Equiv.Perm.sign_one, h₂, h₃]
  simp only [one_smul, Units.neg_smul, map_add, map_neg, TensorProduct.lid_tmul, smul_eq_mul]
  change α x * ω ![y, z] + (-(α y * ω ![x, z]) + -(α z * ω ![y, x])) = _
  rw [pair_skew ω x y]
  ring

end Wedge

variable (R : Type*) [CommRing R] {A L : Type*} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

/-- The degree-two coboundary of `f • ω` is the sum of `d₀₁ f ∧ ω` and `f • d₂₃ ω`.
Expanded on a triple, the anchor Leibniz rule splits each derivative, and the
three signed bracket evaluations all have the common factor `f`. -/
lemma d₂₃_smul (f : A) (ω : TwoCochain A L) :
    d₂₃ R (f • ω) = wedge₁₂ (d₀₁ R f) ω + f • d₂₃ R ω := by
  apply threeCochain_ext
  intro x y z
  simp only [wedge₁₂_apply, d₀₁_apply, d₂₃_apply, add_apply, smul_apply, smul_eq_mul,
    LieRinehartRing.leibniz_mul_right]
  ring

end LieRinehartCohomology
