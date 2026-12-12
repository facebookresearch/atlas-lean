/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModuleConeShiftModels

/-!
# The cone of a map of DG modules

The mapping cone of a map `f : M ⟶ N` of right DG modules over a DG category, built pointwise
from `CochainComplex.mappingCone` of the components of `f` and carrying the diagonal action
`coneActionDegree`. The elementwise laws of `CategoryTheory.EnrichedFunctor.ofDGMap` assemble
those pointwise complexes into a DG module.

`coneAction` is the diagonal action written at an arbitrary target index, so that its
components match the indices of the cochains they are compared with; it agrees with
`coneActionDegree` at the canonical index.

References: Keller, Deriving DG categories, §§2--3;
Brav--Dyckerhoff, arXiv:1606.00619v1, §§2.1/4.2.
-/

set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.DGModuleConeShiftModels

open _root_.CategoryTheory _root_.Opposite
open _root_.CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex CochainComplex.HomComplex

universe u
variable {k : Type u} [CommRing k]

/-- The diagonal cone action of a homogeneous morphism, at an arbitrary target index: the
shifted source block carries the Koszul sign, and the target block is the action on `N`. -/
def coneAction {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ) (p r r' : ℤ)
    (h : r + p = r') (a : DGHom k p x y) :
    (CochainComplex.mappingCone (moduleComponent f x)).X r ⟶
      (CochainComplex.mappingCone (moduleComponent f y)).X r' :=
  (p.negOnePow • (CochainComplex.mappingCone.fst (moduleComponent f x)).val.v r (r + 1) rfl) ≫
      (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v (r + 1) (r' + 1) (by omega) ≫
      (CochainComplex.mappingCone.inl (moduleComponent f y)).v (r' + 1) r' (by omega) +
    (CochainComplex.mappingCone.snd (moduleComponent f x)).v r r (by omega) ≫
      (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r r' h ≫
      (CochainComplex.mappingCone.inr (moduleComponent f y)).f r'

/-- At the canonical target index the flexible cone action is the one the cone model fixes. -/
theorem coneAction_eq_coneActionDegree {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N)
    (x y : Cᵒᵖ) (p r : ℤ) (a : DGHom k p x y) :
    coneAction f x y p r (r + p) rfl a = coneActionDegree f x y p r a :=
  rfl

/-- The cone action of a homogeneous morphism, as a cochain between the pointwise mapping
cones. -/
def coneCochain {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ) (p : ℤ)
    (a : DGHom k p x y) :
    DGHom k p (CochainComplex.mappingCone (moduleComponent f x))
      (CochainComplex.mappingCone (moduleComponent f y)) :=
  (Cochain.mk fun r r' h => coneAction f x y p r r' h a :
    Cochain (CochainComplex.mappingCone (moduleComponent f x))
      (CochainComplex.mappingCone (moduleComponent f y)) p)

@[simp]
theorem coneCochain_v {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y : Cᵒᵖ)
    (p r r' : ℤ) (h : r + p = r') (a : DGHom k p x y) :
    (coneCochain f x y p a : Cochain _ _ p).v r r' h = coneAction f x y p r r' h a :=
  rfl

/-- The cone action of the identity is the identity: the two blocks recombine into the identity
of the mapping cone. -/
theorem coneCochain_dgId {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x : Cᵒᵖ) :
    coneCochain f x x 0 (dgId k x) = dgId k (CochainComplex.mappingCone (moduleComponent f x)) := by
  rw [dgId_linearHomComplex]
  refine Cochain.ext _ _ fun r r' hrr' ↦ ?_
  obtain rfl : r = r' := by omega
  rw [coneCochain_v, coneAction]
  simp only [Int.negOnePow_zero, one_smul, EnrichedFunctor.dgMap_dgId, dgId_linearHomComplex,
    Cochain.ofHom_v, HomologicalComplex.id_f, Category.id_comp]
  simp [CochainComplex.mappingCone.id_X (moduleComponent f x) r (r + 1) rfl]

/-- The cone action of a composite is the composite of the cone actions: the cross terms vanish
because `inl` lands in the kernel of `snd` and `inr` in the kernel of `fst`, and the two
diagonal blocks compose by the actions on `M` and on `N`. -/
theorem coneCochain_dgComp {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (x y z : Cᵒᵖ)
    {p q n : ℤ} (a : DGHom k p x y) (b : DGHom k q y z) (h : p + q = n) :
    coneCochain f x z n (dgComp k a b h) =
      dgComp k (coneCochain f x y p a) (coneCochain f y z q b) h := by
  refine Cochain.ext _ _ fun r r'' hr ↦ ?_
  rw [coneCochain_v, coneAction, EnrichedFunctor.dgMap_dgComp, EnrichedFunctor.dgMap_dgComp,
    dgComp_linearHomComplex, dgComp_linearHomComplex, dgComp_linearHomComplex]
  simp only [Cochain.comp_v _ _ h r (r + p) r'' rfl (by omega),
    Cochain.comp_v _ _ h (r + 1) (r + p + 1) (r'' + 1) (by omega) (by omega),
    coneCochain_v, coneAction, Cochain.units_smul_v, Preadditive.add_comp,
    Preadditive.comp_add, Category.assoc,
    Linear.units_smul_comp, Linear.comp_units_smul,
    CochainComplex.mappingCone.inl_v_fst_v_assoc, CochainComplex.mappingCone.inl_v_snd_v_assoc,
    CochainComplex.mappingCone.inr_f_fst_v_assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc,
    Limits.zero_comp, Limits.comp_zero, add_zero]
  subst h
  simp only [Int.negOnePow_add, mul_smul]
  simp only [smul_comm (Int.negOnePow p) (Int.negOnePow q), smul_zero, zero_add, smul_add]

/-- The degreewise component of a map of DG modules is the component of its degree-zero
cochain. -/
theorem moduleComponent_f {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) (z : Cᵒᵖ) (s : ℤ) :
    (moduleComponent f z).f s = (f.dgApp z : Cochain _ _ 0).v s s (add_zero s) :=
  rfl

/-- A map of DG modules commutes with the action of a homogeneous morphism, componentwise. -/
theorem moduleComponent_dgMap {C : DGCat k} {M N : RightModule k C} (f : M ⟶ N) {x y : Cᵒᵖ}
    {p : ℤ} (a : DGHom k p x y) (r r' : ℤ) (h : r + p = r') :
    (M.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r r' h ≫ (moduleComponent f y).f r' =
      (moduleComponent f x).f r ≫ (N.toEnrichedFunctor.dgMap p a : Cochain _ _ p).v r r' h := by
  have hl := dgComp_v k (M.toEnrichedFunctor.dgMap p a) (f.dgApp y) (add_zero p) r r' r' h
    (add_zero r')
  have hrr := dgComp_v k (f.dgApp x) (N.toEnrichedFunctor.dgMap p a) (zero_add p) r r r'
    (add_zero r) h
  rw [DGNatTrans.dgComp_dgMap_dgApp f a, hrr] at hl
  simpa [moduleComponent_f] using hl.symm

end MathlibExt.CategoryTheory.DGModuleConeShiftModels

end
