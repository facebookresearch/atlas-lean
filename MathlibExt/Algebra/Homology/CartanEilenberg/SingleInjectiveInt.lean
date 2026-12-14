/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Injective.SingleResolutionFunctor
public import MathlibExt.Algebra.Homology.CartanEilenberg.FunctorialResolutionInt
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntModels
public import MathlibExt.Algebra.Homology.SingleResolutionTotal

/-!
# Canonical single-resolution CE models for semisimple abelian categories

The native self-resolution functor gives the existing functorial CE
construction its actual resolution data. Every original integer degree is
retained, while resolution degrees other than zero vanish. That earned
single-column support supplies the original and every cellwise mapped
native total, even when the target has no general product hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

universe uC vC uD vD

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C] [∀ X : C, Injective X]

/-- The existing functorial CE construction applied to actual native self resolutions. -/
def ofSelf (A : CochainComplex C ℤ) : InjectiveCartanEilenbergResolutionInt A :=
  (ExactInjectiveResolutionFunctor.self C).toProjectiveResolutionFunctor.cartanEilenberg A.op

/-- The constructed model retains only the actual resolution-degree-zero column. -/
theorem ofSelf_singleSupport (A : CochainComplex C ℤ) (i q : ℤ) (hq : q ≠ 0) :
    IsZero ((((ofSelf A).bicomplex).X i).X q) := by
  by_cases hqneg : q < 0
  · exact (ofSelf A).vanishes i q hqneg
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
    have hn : n ≠ 0 := by omega
    let P := (ExactInjectiveResolutionFunctor.self C).toProjectiveResolutionFunctor
    let L := P.R.obj (A.op.X i)
    change IsZero ((L.extend ComplexShape.embeddingDownNatToInt).X (n : ℤ))
    have hz : IsZero (L.X n) := by
      change IsZero (Opposite.op (((CochainComplex.single₀ C).obj (A.X i)).X n))
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 (A.X i) n hn).op
    exact hz.of_iso (L.extendXIso ComplexShape.embeddingDownNatToInt (by rfl))

/-- The actual single resolution column earns the original native total. -/
instance ofSelf_hasTotal (A : CochainComplex C ℤ) :
    (ofSelf A).bicomplex.HasTotal (.down ℤ) :=
  hasTotal_of_singleResolutionColumn _ (ofSelf_singleSupport A)

variable (A : CochainComplex C ℤ)
  {D : Type uD} [Category.{vD} D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The actual cellwise coefficient image retains the earned single-column support. -/
theorem ofSelf_mapped_singleSupport (i q : ℤ) (hq : q ≠ 0) :
    IsZero (((F.op.mapBicomplexInt (ofSelf A).bicomplex).X i).X q) :=
  F.op.map_isZero (ofSelf_singleSupport A i q hq)

/-- Only the actual single mapped resolution column is used to earn `HasTotal`. -/
instance ofSelf_mapped_hasTotal :
    (F.op.mapBicomplexInt (ofSelf A).bicomplex).HasTotal (.down ℤ) :=
  hasTotal_of_singleResolutionColumn _ (ofSelf_mapped_singleSupport A F)

/-- The same stored homology-resolution complex compares with the native
self resolution of the original opposite-homology object. -/
def ofSelf_storedHomologySelfIso (q : ℤ) :
    ((ofSelf A).homologyInjectiveResolution q).cocomplex ≅
      (InjectiveResolution.self (Opposite.unop (A.op.homology q))).cocomplex := by
  let P := (ExactInjectiveResolutionFunctor.self C).toProjectiveResolutionFunctor
  let e : ((ofSelf A).homologyResolution q).complex ≅ P.R.obj (A.op.homology q) :=
    eqToIso ((ofSelf A).homologyResolution_complex q) ≪≫ P.homologyComplexIso A.op q
  let e' := (HomologicalComplex.unopFunctor C (.down ℕ)).mapIso e.symm.op
  change ((ofSelf A).homologyResolution q).complex.unop ≅
    (CochainComplex.single₀ C).obj (Opposite.unop (A.op.homology q))
  change ((ofSelf A).homologyResolution q).complex.unop ≅
    (((CochainComplex.single₀ C).obj (Opposite.unop (A.op.homology q))).op).unop at e'
  simpa only [HomologicalComplex.op_unop] using e'

end CochainComplex.InjectiveCartanEilenbergResolutionInt
