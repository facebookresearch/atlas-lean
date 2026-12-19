/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedHomComparison
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Degree-zero units and normalized derived Hom comparison

The native map to the zeroth right-derived functor commutes with natural transformations.
This gives the corresponding unit law for the public derived-isomorphism constructor.

The ordinary Ext-zero/Hom equivalence and an adjunction give an actual normalized degree-zero
comparison. A family which uses that comparison in degree zero and the existing derived Hom
comparison in positive degrees remains natural in coefficient maps. No agreement between the
raw comparison and this normalized zero component is assumed here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
universe uC vC uD vD w v u

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- A natural transformation commutes with the actual native zeroth derived unit. -/
theorem toRightDerivedZero_naturality (α : F ⟶ G) (X : C) :
    α.app X ≫ G.toRightDerivedZero.app X =
      F.toRightDerivedZero.app X ≫ (NatTrans.rightDerived α 0).app X := by
  let R := injectiveResolution X
  let K : CochainComplex D ℕ := (F.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let L : CochainComplex D ℕ := (G.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let t : K ⟶ L := (NatTrans.mapHomologicalComplex α (.up ℕ)).app R.cocomplex
  let cF : F.obj X ⟶ K.cycles 0 := R.toRightDerivedZero' F
  let cG : G.obj X ⟶ L.cycles 0 := R.toRightDerivedZero' G
  let pF : K.cycles 0 ⟶ K.homology 0 := K.homologyπ 0
  let pG : L.cycles 0 ⟶ L.homology 0 := L.homologyπ 0
  let bF := (HomotopyCategory.homologyFunctorFactors D (.up ℕ) 0).inv.app K
  let bG := (HomotopyCategory.homologyFunctorFactors D (.up ℕ) 0).inv.app L
  have hc : α.app X ≫ cG = cF ≫ HomologicalComplex.cyclesMap t 0 := by
    apply (cancel_mono (L.iCycles 0)).1
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles,
      InjectiveResolution.toRightDerivedZero'_comp_iCycles_assoc]
    change α.app X ≫ G.map (R.ι.f 0) = F.map (R.ι.f 0) ≫ α.app (R.cocomplex.X 0)
    exact (α.naturality (R.ι.f 0)).symm
  have hp : HomologicalComplex.cyclesMap t 0 ≫ pG =
      pF ≫ HomologicalComplex.homologyMap t 0 :=
    (HomologicalComplex.homologyπ_naturality t 0).symm
  have hb : HomologicalComplex.homologyMap t 0 ≫ bG =
      bF ≫ (HomotopyCategory.homologyFunctor D (.up ℕ) 0).map
        ((HomotopyCategory.quotient D (.up ℕ)).map t) :=
    (HomotopyCategory.homologyFunctorFactors D (.up ℕ) 0).inv.naturality t
  change α.app X ≫ (cG ≫ pG ≫ bG) =
    (cF ≫ pF ≫ bF) ≫ (HomotopyCategory.homologyFunctor D (.up ℕ) 0).map
      ((HomotopyCategory.quotient D (.up ℕ)).map t)
  calc
    _ = (cF ≫ HomologicalComplex.cyclesMap t 0) ≫ pG ≫ bG := by
      simpa only [Category.assoc] using
        congrArg (fun h : F.obj X ⟶ L.cycles 0 => h ≫ pG ≫ bG) hc
    _ = cF ≫ pF ≫ HomologicalComplex.homologyMap t 0 ≫ bG := by
      simpa only [Category.assoc] using
        congrArg (fun h : K.cycles 0 ⟶ L.homology 0 => cF ≫ h ≫ bG) hp
    _ = cF ≫ pF ≫ bF ≫ (HomotopyCategory.homologyFunctor D (.up ℕ) 0).map
        ((HomotopyCategory.quotient D (.up ℕ)).map t) := by
      simpa only [Category.assoc] using congrArg (fun h => cF ≫ pF ≫ h) hb
    _ = _ := by simp only [Category.assoc]

end CategoryTheory.NatTrans

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The public derived-isomorphism construction preserves the native zero unit. -/
theorem toRightDerivedZero_rightDerivedIsoOfNatIso (e : F ≅ G) (X : C) :
    F.toRightDerivedZero.app X ≫ (rightDerivedIsoOfNatIso e 0).hom.app X =
      e.hom.app X ≫ G.toRightDerivedZero.app X :=
  (NatTrans.toRightDerivedZero_naturality e.hom X).symm

/-- In left-exact functors, the derived isomorphism has the expected degree-zero component. -/
theorem rightDerivedIsoOfNatIso_zero_hom [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    (e : F ≅ G) (X : C) :
    (rightDerivedIsoOfNatIso e 0).hom.app X ≫ G.rightDerivedZeroIsoSelf.hom.app X =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ e.hom.app X := by
  apply (cancel_epi (F.toRightDerivedZero.app X)).1
  calc
    _ = (F.toRightDerivedZero.app X ≫ (rightDerivedIsoOfNatIso e 0).hom.app X) ≫
        G.rightDerivedZeroIsoSelf.hom.app X := (Category.assoc _ _ _).symm
    _ = (e.hom.app X ≫ G.toRightDerivedZero.app X) ≫
        G.rightDerivedZeroIsoSelf.hom.app X := by
      rw [toRightDerivedZero_rightDerivedIsoOfNatIso]
    _ = e.hom.app X := by
      rw [Category.assoc, G.rightDerivedZeroIsoSelf_inv_hom_id_app, Category.comp_id]
    _ = F.toRightDerivedZero.app X ≫
        (F.rightDerivedZeroIsoSelf.hom.app X ≫ e.hom.app X) := by
      rw [← Category.assoc, F.rightDerivedZeroIsoSelf_inv_hom_id_app, Category.id_comp]

end CategoryTheory.Functor

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- The Ext-zero/Hom equivalence preserves the coefficient postcomposition map. -/
theorem addEquiv₀_postcomp {Z Q Q' : C} (f : Q ⟶ Q') (x : Ext.{w} Z Q 0) :
    addEquiv₀ (x.comp (mk₀.{w, v, u} f) (add_zero 0)) = addEquiv₀ x ≫ f := by
  apply (mk₀_bijective Z Q').injective
  simp only [← mk₀_comp_mk₀, mk₀_addEquiv₀_apply]

end CategoryTheory.Abelian.Ext

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- An ordinary Hom representation gives its canonical Ext-zero natural isomorphism. -/
def zeroHomIsoOfHomEquiv (Z : C) (G : C ⥤ AddCommGrpCat.{w})
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) :
    extFunctorObj.{w, v, u} Z 0 ≅ G := by
  refine NatIso.ofComponents (fun Q =>
    ((Ext.addEquiv₀).trans (a Q)).toAddCommGrpIso) ?_
  intro Q Q' f
  apply AddCommGrpCat.ext
  intro x
  change a Q' (Ext.addEquiv₀ (x.comp (Ext.mk₀.{w, v, u} f) (add_zero 0))) =
    G.map f (a Q (Ext.addEquiv₀ x))
  rw [Ext.addEquiv₀_postcomp]
  exact ha f (Ext.addEquiv₀ x)

variable [HasInjectiveResolutions C]

/-- The Ext-zero comparison followed by the inverse native zeroth derived isomorphism. -/
def zeroDerivedHomIsoOfHomEquiv (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    [PreservesFiniteLimits G]
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) :
    extFunctorObj.{w, v, u} Z 0 ≅ G.rightDerived 0 :=
  zeroHomIsoOfHomEquiv Z G a ha ≪≫ G.rightDerivedZeroIsoSelf.symm

/-- The degree-zero comparison has exactly the native Hom representation as normalization. -/
theorem zeroDerivedHomIsoOfHomEquiv_apply (Z : C) (G : C ⥤ AddCommGrpCat.{w}) [G.Additive]
    [PreservesFiniteLimits G]
    (a : ∀ Q : C, (Z ⟶ Q) ≃+ G.obj Q)
    (ha : ∀ {Q Q' : C} (f : Q ⟶ Q') (g : Z ⟶ Q),
      a Q' (g ≫ f) = G.map f (a Q g)) (Q : C) (x : Ext.{w} Z Q 0) :
    G.rightDerivedZeroIsoSelf.hom.app Q
        ((zeroDerivedHomIsoOfHomEquiv Z G a ha).hom.app Q x) =
      a Q (Ext.addEquiv₀ x) := by
  change G.rightDerivedZeroIsoSelf.hom.app Q
    (G.rightDerivedZeroIsoSelf.inv.app Q (a Q (Ext.addEquiv₀ x))) = _
  exact ConcreteCategory.congr_hom (Iso.inv_hom_id_app G.rightDerivedZeroIsoSelf Q)
    (a Q (Ext.addEquiv₀ x))

end CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C]
  {F : AddCommGrpCat.{w} ⥤ C} {G : C ⥤ AddCommGrpCat.{w}} [F.Additive]

/-- Integer evaluation after the actual adjunction Hom equivalence. -/
def integerHomAddEquiv (adj : F ⊣ G) (Q : C) :
    (F.obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ Q) ≃+ G.obj Q :=
  (adj.homAddEquiv (AddCommGrpCat.of (ULift.{w} ℤ)) Q).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv (G.obj Q))

/-- The integer Hom equivalence preserves coefficient postcomposition. -/
theorem integerHomAddEquiv_naturality (adj : F ⊣ G) {Q Q' : C}
    (f : Q ⟶ Q') (g : F.obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ Q) :
    adj.integerHomAddEquiv Q' (g ≫ f) = G.map f (adj.integerHomAddEquiv Q g) := by
  dsimp only [integerHomAddEquiv, AddEquiv.trans_apply, Adjunction.homAddEquiv_apply]
  rw [adj.homEquiv_naturality_right]
  rfl

/-- Changing the chosen right adjoint transports the same integer Hom evaluation. -/
theorem integerHomAddEquiv_rightAdjointUniq {G' : C ⥤ AddCommGrpCat.{w}}
    (adj : F ⊣ G) (adj' : F ⊣ G') (Q : C)
    (g : F.obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ Q) :
    (adj.rightAdjointUniq adj').hom.app Q (adj.integerHomAddEquiv Q g) =
      adj'.integerHomAddEquiv Q g := by
  have h : adj.homEquiv _ Q g ≫ (adj.rightAdjointUniq adj').hom.app Q =
      adj'.homEquiv _ Q g := by
    rw [adj.homEquiv_unit, adj'.homEquiv_unit, Category.assoc,
      (adj.rightAdjointUniq adj').hom.naturality g, ← Category.assoc,
      unit_rightAdjointUniq_hom_app]
  change AddCommGrpCat.uliftZMultiplesAddEquiv (G'.obj Q)
      (adj.homEquiv _ Q g ≫ (adj.rightAdjointUniq adj').hom.app Q) =
    AddCommGrpCat.uliftZMultiplesAddEquiv (G'.obj Q) (adj'.homEquiv _ Q g)
  exact congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv (G'.obj Q)) h

variable [EnoughInjectives C] [HasExt.{w} C]

/-- A natural comparison in every degree, normalized by the actual native zero unit.
Positive-degree components are the unchanged derived Hom comparison. -/
def normalizedExtRightDerivedIso (adj : F ⊣ G) (n : ℕ) :
    letI : G.Additive := adj.right_adjoint_additive
    Abelian.extFunctorObj.{w, v, u} (F.obj (AddCommGrpCat.of (ULift.{w} ℤ))) n ≅
      G.rightDerived n := by
  letI : G.Additive := adj.right_adjoint_additive
  letI : G.IsRightAdjoint := adj.isRightAdjoint
  exact match n with
  | 0 => Abelian.zeroDerivedHomIsoOfHomEquiv _ G (adj.integerHomAddEquiv)
      (fun f g => adj.integerHomAddEquiv_naturality f g)
  | n + 1 => adj.extRightDerivedIso (n + 1)

/-- No positive-degree component is changed by the normalization. -/
@[simp]
theorem normalizedExtRightDerivedIso_succ (adj : F ⊣ G) (n : ℕ) :
    letI : G.Additive := adj.right_adjoint_additive
    adj.normalizedExtRightDerivedIso (n + 1) = adj.extRightDerivedIso (n + 1) := by
  letI : G.Additive := adj.right_adjoint_additive
  rfl

/-- The normalized comparison has the prescribed native degree-zero evaluation. -/
theorem normalizedExtRightDerivedIso_zero_apply (adj : F ⊣ G) (Q : C)
    (x : Abelian.Ext.{w} (F.obj (AddCommGrpCat.of (ULift.{w} ℤ))) Q 0) :
    letI : G.Additive := adj.right_adjoint_additive
    letI : G.IsRightAdjoint := adj.isRightAdjoint
    G.rightDerivedZeroIsoSelf.hom.app Q
        ((adj.normalizedExtRightDerivedIso 0).hom.app Q x) =
      adj.integerHomAddEquiv Q (Abelian.Ext.addEquiv₀ x) := by
  letI : G.Additive := adj.right_adjoint_additive
  letI : G.IsRightAdjoint := adj.isRightAdjoint
  exact Abelian.zeroDerivedHomIsoOfHomEquiv_apply _ G (adj.integerHomAddEquiv)
    (fun f g => adj.integerHomAddEquiv_naturality f g) Q x

/-- The family gives actual additive equivalences on coefficient objects. -/
def normalizedExtRightDerivedAddEquiv (adj : F ⊣ G) (Q : C) (n : ℕ) :
    letI : G.Additive := adj.right_adjoint_additive
    Abelian.Ext.{w} (F.obj (AddCommGrpCat.of (ULift.{w} ℤ))) Q n ≃+
      (G.rightDerived n).obj Q := by
  letI : G.Additive := adj.right_adjoint_additive
  exact ((adj.normalizedExtRightDerivedIso n).app Q).addCommGroupIsoToAddEquiv

/-- Coefficient naturality holds in both the normalized zero and unchanged positive degrees. -/
theorem normalizedExtRightDerivedAddEquiv_naturality (adj : F ⊣ G) {Q Q' : C}
    (f : Q ⟶ Q') (n : ℕ)
    (x : Abelian.Ext.{w} (F.obj (AddCommGrpCat.of (ULift.{w} ℤ))) Q n) :
    letI : G.Additive := adj.right_adjoint_additive
    adj.normalizedExtRightDerivedAddEquiv Q' n
        (x.comp (Abelian.Ext.mk₀.{w, v, u} f) (add_zero n)) =
      (G.rightDerived n).map f (adj.normalizedExtRightDerivedAddEquiv Q n x) := by
  letI : G.Additive := adj.right_adjoint_additive
  let e := adj.normalizedExtRightDerivedIso n
  change e.hom.app Q' (x.comp (Abelian.Ext.mk₀.{w, v, u} f) (add_zero n)) =
    (G.rightDerived n).map f (e.hom.app Q x)
  exact ConcreteCategory.congr_hom (e.hom.naturality f) x

end CategoryTheory.Adjunction
