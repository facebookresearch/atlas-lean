/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Tactic.NormNum

/-!
# Deriving the small degree-zero Ext functor

The functor `Ext^0(Z,-)` takes values in the universe supplied by `HasExt`,
independently of the category's Hom universe. Applying it to an injective
resolution gives cycles in that same coefficient universe. The native
Hom equivalence sends each cycle to its resolution morphism, and the native
resolution Ext constructor gives its degree-`n` Ext class. Kernel and
cokernel descriptions identify the resulting homology with Ext.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex.HomComplex

universe w v u

namespace CategoryTheory.Abelian.ExtZeroResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (Z : C) {Y : C} (I : InjectiveResolution Y)

/-- Degree-zero Ext with carriers in the given Ext universe. -/
abbrev functor : C ⥤ AddCommGrpCat.{w} := Abelian.extFunctorObj.{w} Z 0

/-- The supplied resolution after applying small degree-zero Ext. -/
abbrev mappedCocomplex : CochainComplex AddCommGrpCat.{w} ℕ :=
  ((functor.{w} Z).mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- Degree-zero postcomposition becomes ordinary composition under the
native additive Hom equivalence. -/
theorem addEquiv₀_postcomp {A B : C} (g : A ⟶ B) (x : Ext.{w} Z A 0) :
    Ext.addEquiv₀.{w} (x.comp (Ext.mk₀.{w} g) (add_zero 0)) = Ext.addEquiv₀.{w} x ≫ g := by
  apply (Ext.mk₀_bijective.{w} Z B).injective
  rw [Ext.mk₀_addEquiv₀_apply.{w}, ← Ext.mk₀_comp_mk₀, Ext.mk₀_addEquiv₀_apply.{w}]

/-- The actual resolution morphism represented by a small Ext cycle. -/
def cycleHom (n : ℕ) (x : ((mappedCocomplex.{w} Z I).sc n).g.hom.ker) :
    Z ⟶ I.cocomplex.X n := Ext.addEquiv₀.{w} x.val

/-- A small degree-zero Ext cycle is a genuine resolution cocycle. -/
theorem cycleHom_condition (n : ℕ)
    (x : ((mappedCocomplex.{w} Z I).sc n).g.hom.ker) :
    cycleHom.{w} Z I n x ≫ I.cocomplex.d n (n + 1) = 0 := by
  have hx : x.val.comp
      (Ext.mk₀.{w} (I.cocomplex.d n ((ComplexShape.up ℕ).next n))) (add_zero 0) = 0 :=
    x.property
  have h : cycleHom.{w} Z I n x ≫
      I.cocomplex.d n ((ComplexShape.up ℕ).next n) = 0 := by
    change Ext.addEquiv₀.{w} x.val ≫
      I.cocomplex.d n ((ComplexShape.up ℕ).next n) = 0
    exact (addEquiv₀_postcomp.{w} Z
      (I.cocomplex.d n ((ComplexShape.up ℕ).next n)) x.val).symm.trans
        (by simp only [hx, map_zero])
  have hn : (ComplexShape.up ℕ).next n = n + 1 :=
    ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
  exact hn ▸ h

/-- The actual projection from small cycles to native Ext. -/
def cycleToExt (n : ℕ) :
    AddCommGrpCat.of (((mappedCocomplex.{w} Z I).sc n).g.hom.ker) ⟶
      AddCommGrpCat.of (Ext.{w} Z Y n) :=
  AddCommGrpCat.ofHom
    { toFun x := I.extMk (cycleHom.{w} Z I n x) (n + 1) rfl
        (cycleHom_condition.{w} Z I n x)
      map_zero' := by
        change I.extMk (Ext.addEquiv₀.{w} (0 : Ext.{w} Z (I.cocomplex.X n) 0)) _ _ _ = 0
        simpa only [(Ext.addEquiv₀.{w} (X := Z) (Y := I.cocomplex.X n)).map_zero] using
          I.extMk_zero (X := Z) (n + 1) rfl
      map_add' x y := by
        change I.extMk (Ext.addEquiv₀.{w} (x.val + y.val)) _ _ _ =
          I.extMk (Ext.addEquiv₀.{w} x.val) _ _ _ + I.extMk (Ext.addEquiv₀.{w} y.val) _ _ _
        let f := Ext.addEquiv₀.{w} x.val
        let g := Ext.addEquiv₀.{w} y.val
        have hf : f ≫ I.cocomplex.d n (n + 1) = 0 := cycleHom_condition.{w} Z I n x
        have hg : g ≫ I.cocomplex.d n (n + 1) = 0 := cycleHom_condition.{w} Z I n y
        have hfg : (f + g) ≫ I.cocomplex.d n (n + 1) = 0 := by
          rw [Preadditive.add_comp, hf, hg, add_zero]
        let P := {a : Z ⟶ I.cocomplex.X n // a ≫ I.cocomplex.d n (n + 1) = 0}
        let reader : P → Ext.{w} Z Y n := fun a ↦ I.extMk a.val (n + 1) rfl a.property
        let a : P := ⟨Ext.addEquiv₀.{w} (x.val + y.val), cycleHom_condition.{w} Z I n (x + y)⟩
        let b : P := ⟨f + g, hfg⟩
        have hab : a = b := Subtype.ext
          ((Ext.addEquiv₀.{w} (X := Z) (Y := I.cocomplex.X n)).map_add x.val y.val)
        exact (congrArg reader hab).trans (I.add_extMk f g (n + 1) rfl hf hg).symm }

private theorem extMk_zero_eq_zero (f : Z ⟶ I.cocomplex.X 0)
    (hf : f ≫ I.cocomplex.d 0 1 = 0) (hz : I.extMk f 1 rfl hf = 0) : f = 0 := by
  have h : I.extEquivCohomologyClass (I.extMk f 1 rfl hf) = 0 := by
    rw [hz]
    exact I.extEquivCohomologyClass_zero Z 0
  rw [I.extEquivCohomologyClass_extMk,
    CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
    CochainComplex.HomComplex.Cocycle.fromSingleMk_mem_coboundaries_iff
      _ _ _ _ _ (-1) (by norm_num)] at h
  obtain ⟨g, hg⟩ := h
  have hneg : IsZero (I.cochainComplex.X (-1)) :=
    CochainComplex.isZero_of_isStrictlyGE _ 0 _ (by norm_num)
  have hg0 : g = 0 := IsZero.eq_of_tgt hneg g 0
  rw [hg0, zero_comp] at hg
  have hi : f ≫ (I.cochainComplexXIso (0 : ℤ) 0 rfl).inv = 0 := hg.symm
  have hback := congrArg (fun a ↦ a ≫ (I.cochainComplexXIso (0 : ℤ) 0 rfl).hom) hi
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using hback

/-- An incoming small Ext boundary represents the corresponding
composition with the original resolution differential. -/
theorem cycleHom_abToCycles (n : ℕ) (x : ((mappedCocomplex.{w} Z I).sc n).X₁) :
    cycleHom.{w} Z I n (((mappedCocomplex.{w} Z I).sc n).abToCycles x) =
      Ext.addEquiv₀.{w} x ≫ I.cocomplex.d ((ComplexShape.up ℕ).prev n) n :=
  addEquiv₀_postcomp.{w} Z _ x

/-- Every incoming boundary has zero native Ext class. -/
theorem abToCycles_cycleToExt (n : ℕ) :
    AddCommGrpCat.ofHom (((mappedCocomplex.{w} Z I).sc n).abToCycles) ≫
        cycleToExt.{w} Z I n = 0 := by
  apply AddCommGrpCat.ext
  intro x
  cases n with
  | zero =>
      let S := (mappedCocomplex.{w} Z I).sc 0
      have hf : S.f = 0 := by
        change (functor.{w} Z).map
          (I.cocomplex.d ((ComplexShape.up ℕ).prev 0) 0) = 0
        have hd : I.cocomplex.d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
          I.cocomplex.shape _ _ (by simp only [ComplexShape.up_Rel]; omega)
        rw [hd, Functor.map_zero]
      have hzero : S.abToCycles x = 0 := by
        apply Subtype.ext
        change S.f x = 0
        exact ConcreteCategory.congr_hom hf x
      change cycleToExt.{w} Z I 0 (S.abToCycles x) = 0
      rw [hzero, map_zero]
  | succ n =>
      have hp : (ComplexShape.up ℕ).prev (n + 1) + 1 = n + 1 := by
        rw [ComplexShape.prev_eq' _ (ComplexShape.up_mk n (n + 1) rfl)]
      change I.extMk
        (cycleHom.{w} Z I (n + 1) (((mappedCocomplex.{w} Z I).sc (n + 1)).abToCycles x))
        (n + 2) rfl (cycleHom_condition.{w} Z I (n + 1)
          (((mappedCocomplex.{w} Z I).sc (n + 1)).abToCycles x)) = 0
      apply (I.extMk_eq_zero_iff _ _ _ _ ((ComplexShape.up ℕ).prev (n + 1)) hp).2
      exact ⟨Ext.addEquiv₀.{w} x, (cycleHom_abToCycles.{w} Z I (n + 1) x).symm⟩

/-- Every native Ext class has an actual small cycle in the
Ext-zero complex of the supplied resolution. -/
theorem cycleToExt_surjective (n : ℕ) : Function.Surjective (cycleToExt.{w} Z I n) := by
  intro e
  obtain ⟨f, hf, hfe⟩ := I.extMk_surjective e (n + 1) rfl
  have hn : (ComplexShape.up ℕ).next n = n + 1 :=
    ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
  have hdefault : f ≫ I.cocomplex.d n ((ComplexShape.up ℕ).next n) = 0 := by
    exact hn.symm ▸ hf
  have hx : ((mappedCocomplex.{w} Z I).sc n).g (Ext.mk₀.{w} f) = 0 := by
    change (Ext.mk₀.{w} f).comp
      (Ext.mk₀.{w} (I.cocomplex.d n ((ComplexShape.up ℕ).next n))) (add_zero 0) = 0
    rw [Ext.mk₀_comp_mk₀, hdefault, Ext.mk₀_zero]
  let x : ((mappedCocomplex.{w} Z I).sc n).g.hom.ker := ⟨Ext.mk₀.{w} f, hx⟩
  refine ⟨x, ?_⟩
  have hc : cycleHom.{w} Z I n x = f := by
    change Ext.addEquiv₀.{w} (Ext.mk₀.{w} f) = f
    exact Ext.addEquiv₀.{w}.apply_symm_apply f
  change I.extMk (cycleHom.{w} Z I n x) (n + 1) rfl
    (cycleHom_condition.{w} Z I n x) = e
  simpa only [hc] using hfe

/-- The kernel of the small cycle projection is its incoming boundary
image, including degree zero. -/
theorem cycleToExt_kernel (n : ℕ)
    (x : ((mappedCocomplex.{w} Z I).sc n).g.hom.ker)
    (hx : cycleToExt.{w} Z I n x = 0) :
    ∃ a : ((mappedCocomplex.{w} Z I).sc n).X₁,
      ((mappedCocomplex.{w} Z I).sc n).abToCycles a = x := by
  cases n with
  | zero =>
      have hc : cycleHom.{w} Z I 0 x = 0 :=
        extMk_zero_eq_zero.{w} Z I _ (cycleHom_condition.{w} Z I 0 x) hx
      have hv : x.val = 0 := by
        rw [← Ext.mk₀_addEquiv₀_apply.{w} x.val]
        change Ext.mk₀.{w} (cycleHom.{w} Z I 0 x) = 0
        rw [hc, Ext.mk₀_zero]
      refine ⟨0, ?_⟩
      apply Subtype.ext
      change ((mappedCocomplex.{w} Z I).sc 0).f 0 = x.val
      rw [map_zero, hv]
  | succ n =>
      have hp : (ComplexShape.up ℕ).prev (n + 1) + 1 = n + 1 := by
        rw [ComplexShape.prev_eq' _ (ComplexShape.up_mk n (n + 1) rfl)]
      obtain ⟨a, ha⟩ := (I.extMk_eq_zero_iff _ (n + 2) rfl
        (cycleHom_condition.{w} Z I (n + 1) x)
        ((ComplexShape.up ℕ).prev (n + 1)) hp).1 hx
      refine ⟨Ext.mk₀.{w} a, ?_⟩
      apply Subtype.ext
      change (Ext.mk₀.{w} a).comp
        (Ext.mk₀.{w} (I.cocomplex.d ((ComplexShape.up ℕ).prev (n + 1)) (n + 1)))
        (add_zero 0) = x.val
      rw [Ext.mk₀_comp_mk₀, ha]
      exact Ext.mk₀_addEquiv₀_apply.{w} x.val

/-- The actual small cycles and native Ext form an exact sequence. -/
def cycleSequence (n : ℕ) : ShortComplex AddCommGrpCat.{w} :=
  ShortComplex.mk
    (AddCommGrpCat.ofHom (((mappedCocomplex.{w} Z I).sc n).abToCycles))
    (cycleToExt.{w} Z I n) (abToCycles_cycleToExt.{w} Z I n)

theorem cycleSequence_exact (n : ℕ) : (cycleSequence.{w} Z I n).Exact :=
  ((cycleSequence.{w} Z I n).ab_exact_iff).2
    (fun x hx ↦ cycleToExt_kernel.{w} Z I n x hx)

/-- The small cycle projection is the cokernel of the incoming boundary. -/
def cycleToExt_isCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ (cycleToExt.{w} Z I n)
      (abToCycles_cycleToExt.{w} Z I n)) := by
  haveI : Epi (cycleSequence.{w} Z I n).g := by
    change Epi (cycleToExt.{w} Z I n)
    exact (AddCommGrpCat.epi_iff_surjective _).2 (cycleToExt_surjective.{w} Z I n)
  exact (cycleSequence_exact.{w} Z I n).gIsCokernel

/-- Native kernel data and the actual Ext cokernel give homology data for
small degree-zero Ext applied to the supplied resolution. -/
def homologyData (n : ℕ) : ((mappedCocomplex.{w} Z I).sc n).LeftHomologyData := by
  let S := (mappedCocomplex.{w} Z I).sc n
  let h := S.abLeftHomologyData
  have hf' : h.f' = AddCommGrpCat.ofHom S.abToCycles := S.abLeftHomologyData_f'
  exact
    { K := h.K
      H := AddCommGrpCat.of (Ext.{w} Z Y n)
      i := h.i
      π := cycleToExt.{w} Z I n
      wi := h.wi
      hi := h.hi
      wπ := by
        change h.f' ≫ cycleToExt.{w} Z I n = 0
        exact (congrArg (fun k => k ≫ cycleToExt.{w} Z I n) hf').trans
          (abToCycles_cycleToExt.{w} Z I n)
      hπ := by
        have hf'' : h.hi.lift (KernelFork.ofι S.f S.zero) =
            AddCommGrpCat.ofHom S.abToCycles := hf'
        exact CokernelCofork.isColimitOfIsColimitOfIff'
          (cycleToExt_isCokernel.{w} Z I n)
          (h.hi.lift (KernelFork.ofι S.f S.zero)) (by
            intro W k
            rw [hf'']) }

/-- The small resolution comparison uses the native abelian-group
kernel chart for its cycles. -/
theorem homologyData_cyclesIso (n : ℕ) :
    (homologyData.{w} Z I n).cyclesIso = ((mappedCocomplex.{w} Z I).sc n).abCyclesIso := rfl

variable [HasInjectiveResolutions C]

/-- Deriving small degree-zero Ext on a supplied injective resolution
computes the native higher Ext object at the same universe. -/
def rightDerivedObjIso (n : ℕ) :
    ((functor.{w} Z).rightDerived n).obj Y ≅ AddCommGrpCat.of (Ext.{w} Z Y n) :=
  I.isoRightDerivedObj (functor.{w} Z) n ≪≫ (homologyData.{w} Z I n).homologyIso

/-- A supplied resolution cocycle gives an actual small Ext-zero cycle. -/
def cycleOfHom (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    ((mappedCocomplex.{w} Z I).sc n).g.hom.ker := by
  refine ⟨Ext.mk₀.{w} f, ?_⟩
  have hn : (ComplexShape.up ℕ).next n = n + 1 :=
    ComplexShape.next_eq' _ (ComplexShape.up_mk _ _ rfl)
  have hd : f ≫ I.cocomplex.d n ((ComplexShape.up ℕ).next n) = 0 := by
    exact hn.symm ▸ hf
  change (Ext.mk₀.{w} f).comp
    (Ext.mk₀.{w} (I.cocomplex.d n ((ComplexShape.up ℕ).next n))) (add_zero 0) = 0
  rw [Ext.mk₀_comp_mk₀, hd, Ext.mk₀_zero]

/-- The cycle projection retains the literal native resolution Ext class. -/
theorem cycleToExt_cycleOfHom (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    cycleToExt.{w} Z I n (cycleOfHom.{w} Z I n f hf) = I.extMk f (n + 1) rfl hf := by
  have h : cycleHom.{w} Z I n (cycleOfHom.{w} Z I n f hf) = f := by
    change Ext.addEquiv₀.{w} (Ext.mk₀.{w} f) = f
    exact Ext.addEquiv₀.{w}.apply_symm_apply f
  change I.extMk (cycleHom.{w} Z I n (cycleOfHom.{w} Z I n f hf)) (n + 1) rfl
    (cycleHom_condition.{w} Z I n (cycleOfHom.{w} Z I n f hf)) = _
  simpa only [h] using (rfl : I.extMk f (n + 1) rfl hf = I.extMk f (n + 1) rfl hf)

/-- The inverse derived-to-Ext comparison reads the same raw resolution
cycle through the native homology projection and resolution comparison. -/
theorem rightDerivedObjIso_inv_extMk (n : ℕ) (f : Z ⟶ I.cocomplex.X n)
    (hf : f ≫ I.cocomplex.d n (n + 1) = 0) :
    (rightDerivedObjIso.{w} Z I n).inv (I.extMk f (n + 1) rfl hf) =
      (I.isoRightDerivedObj (functor.{w} Z) n).inv
        (((mappedCocomplex.{w} Z I).sc n).homologyπ
          ((homologyData.{w} Z I n).cyclesIso.inv (cycleOfHom.{w} Z I n f hf))) := by
  have h := ConcreteCategory.congr_hom
    (homologyData.{w} Z I n).π_comp_homologyIso_inv (cycleOfHom.{w} Z I n f hf)
  change (homologyData.{w} Z I n).homologyIso.inv
    (cycleToExt.{w} Z I n (cycleOfHom.{w} Z I n f hf)) = _ at h
  rw [cycleToExt_cycleOfHom] at h
  change (I.isoRightDerivedObj (functor.{w} Z) n).inv
    ((homologyData.{w} Z I n).homologyIso.inv _) = _
  exact congrArg (I.isoRightDerivedObj (functor.{w} Z) n).inv h

variable {Y' : C} (J : InjectiveResolution Y') {f : Y ⟶ Y'}
  (φ : InjectiveResolution.Hom I J f)

/-- The native short-complex map induced by an actual resolution lift. -/
abbrev resolutionShortComplexMap (n : ℕ) :
    (mappedCocomplex.{w} Z I).sc n ⟶ (mappedCocomplex.{w} Z J).sc n :=
  (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{w} (ComplexShape.up ℕ) n).map
    (((functor.{w} Z).mapHomologicalComplex (ComplexShape.up ℕ)).map φ.hom)

/-- The small kernel-cycle map induced by an actual resolution lift. -/
def resolutionCyclesMap (n : ℕ) :
    AddCommGrpCat.of (((mappedCocomplex.{w} Z I).sc n).g.hom.ker) ⟶
      AddCommGrpCat.of (((mappedCocomplex.{w} Z J).sc n).g.hom.ker) :=
  AddCommGrpCat.ofHom
    { toFun x := ⟨(resolutionShortComplexMap.{w} Z I J φ n).τ₂ x.val, by
        have h := ConcreteCategory.congr_hom
          (resolutionShortComplexMap.{w} Z I J φ n).comm₂₃ x.val
        simp only [ConcreteCategory.comp_apply] at h
        rw [x.property, map_zero] at h
        exact h⟩
      map_zero' := by
        apply Subtype.ext
        exact map_zero _
      map_add' x y := by
        apply Subtype.ext
        exact map_add _ _ _ }

/-- The Hom equivalence reads the small resolution cycle map as literal
composition with the degree-`n` lift. -/
theorem cycleHom_resolutionCyclesMap (n : ℕ)
    (x : ((mappedCocomplex.{w} Z I).sc n).g.hom.ker) :
    cycleHom.{w} Z J n (resolutionCyclesMap.{w} Z I J φ n x) =
      cycleHom.{w} Z I n x ≫ φ.hom.f n :=
  addEquiv₀_postcomp.{w} Z (φ.hom.f n) x.val

/-- A resolution lift induces actual homology map data whose Ext map is
postcomposition by its coefficient morphism. -/
def resolutionHomologyMapData (n : ℕ) :
    ShortComplex.LeftHomologyMapData (resolutionShortComplexMap.{w} Z I J φ n)
      (homologyData.{w} Z I n) (homologyData.{w} Z J n) where
  φK := resolutionCyclesMap.{w} Z I J φ n
  φH := AddCommGrpCat.ofHom ((Ext.mk₀.{w} f).postcomp Z (add_zero n))
  commi := by
    apply AddCommGrpCat.ext
    intro x
    rfl
  commf' := by
    let hI := homologyData.{w} Z I n
    let hJ := homologyData.{w} Z J n
    let θ := resolutionShortComplexMap.{w} Z I J φ n
    have hi : resolutionCyclesMap.{w} Z I J φ n ≫ hJ.i = hI.i ≫ θ.τ₂ := by
      apply AddCommGrpCat.ext
      intro x
      rfl
    apply (cancel_mono hJ.i).1
    calc
      (hI.f' ≫ resolutionCyclesMap.{w} Z I J φ n) ≫ hJ.i =
          hI.f' ≫ (hI.i ≫ θ.τ₂) :=
        (Category.assoc _ _ _).trans (congrArg (fun a ↦ hI.f' ≫ a) hi)
      _ = ((mappedCocomplex.{w} Z I).sc n).f ≫ θ.τ₂ :=
        (Category.assoc _ _ _).symm.trans
          (congrArg (fun a ↦ a ≫ θ.τ₂) hI.f'_i)
      _ = θ.τ₁ ≫ ((mappedCocomplex.{w} Z J).sc n).f := θ.comm₁₂.symm
      _ = (θ.τ₁ ≫ hJ.f') ≫ hJ.i :=
        (congrArg (fun a ↦ θ.τ₁ ≫ a) hJ.f'_i.symm).trans
          (Category.assoc _ _ _).symm
  commπ := by
    change cycleToExt.{w} Z I n ≫
        AddCommGrpCat.ofHom ((Ext.mk₀.{w} f).postcomp Z (add_zero n)) =
      resolutionCyclesMap.{w} Z I J φ n ≫ cycleToExt.{w} Z J n
    apply AddCommGrpCat.ext
    intro x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    change (I.extMk (cycleHom.{w} Z I n x) (n + 1) rfl
      (cycleHom_condition.{w} Z I n x)).comp
      (Ext.mk₀.{w} f) (add_zero n) =
        J.extMk (cycleHom.{w} Z J n (resolutionCyclesMap.{w} Z I J φ n x))
          (n + 1) rfl (cycleHom_condition.{w} Z J n
            (resolutionCyclesMap.{w} Z I J φ n x))
    have hcycle : cycleHom.{w} Z J n (resolutionCyclesMap.{w} Z I J φ n x) =
        cycleHom.{w} Z I n x ≫ φ.hom.f n :=
      cycleHom_resolutionCyclesMap.{w} Z I J φ n x
    have hcomp :
        (cycleHom.{w} Z I n x ≫ φ.hom.f n) ≫ J.cocomplex.d n (n + 1) = 0 := by
      rw [← hcycle]
      exact cycleHom_condition.{w} Z J n (resolutionCyclesMap.{w} Z I J φ n x)
    let P := {a : Z ⟶ J.cocomplex.X n // a ≫ J.cocomplex.d n (n + 1) = 0}
    let reader : P → Ext.{w} Z Y' n := fun z ↦ J.extMk z.val (n + 1) rfl z.property
    let z₀ : P :=
      ⟨cycleHom.{w} Z J n (resolutionCyclesMap.{w} Z I J φ n x),
        cycleHom_condition.{w} Z J n (resolutionCyclesMap.{w} Z I J φ n x)⟩
    let z₁ : P := ⟨cycleHom.{w} Z I n x ≫ φ.hom.f n, hcomp⟩
    have hz : z₀ = z₁ := Subtype.ext hcycle
    have hmk := congrArg reader hz
    exact (I.extMk_comp_mk₀ (cycleHom.{w} Z I n x) (n + 1) rfl
      (cycleHom_condition.{w} Z I n x) φ).trans hmk.symm

/-- The actual derived coefficient map commutes with the small
resolution-to-Ext comparison. -/
theorem rightDerivedObjIso_naturality (n : ℕ) :
    ((functor.{w} Z).rightDerived n).map f ≫ (rightDerivedObjIso.{w} Z J n).hom =
      (rightDerivedObjIso.{w} Z I n).hom ≫
        AddCommGrpCat.ofHom ((Ext.mk₀.{w} f).postcomp Z (add_zero n)) := by
  let G := functor.{w} Z
  let φ : InjectiveResolution.Hom I J f :=
    { hom := InjectiveResolution.desc f J I
      ι_f_zero_comp_hom_f_zero :=
        congrArg (fun a ↦ a.f 0) (InjectiveResolution.desc_commutes f J I) }
  let θ := resolutionShortComplexMap.{w} Z I J φ n
  have hmap := Functor.rightDerived_map_eq G n f φ.hom φ.ι_comp_hom
  have hhom := ShortComplex.LeftHomologyMapData.homologyMap_comm θ
    (resolutionHomologyMapData.{w} Z I J φ n)
  have hshort :
      (G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat.{w} (ComplexShape.up ℕ) n).map
          φ.hom = ShortComplex.homologyMap θ := rfl
  have hcancel : (J.isoRightDerivedObj G n).inv ≫
      ((J.isoRightDerivedObj G n).hom ≫ (homologyData.{w} Z J n).homologyIso.hom) =
        (homologyData.{w} Z J n).homologyIso.hom := by
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hφH : (resolutionHomologyMapData.{w} Z I J φ n).φH =
      AddCommGrpCat.ofHom ((Ext.mk₀.{w} f).postcomp Z (add_zero n)) := rfl
  rw [hmap, hshort]
  change ((I.isoRightDerivedObj G n).hom ≫ ShortComplex.homologyMap θ ≫
      (J.isoRightDerivedObj G n).inv) ≫
      ((J.isoRightDerivedObj G n).hom ≫ (homologyData.{w} Z J n).homologyIso.hom) =
    ((I.isoRightDerivedObj G n).hom ≫ (homologyData.{w} Z I n).homologyIso.hom) ≫
      AddCommGrpCat.ofHom ((Ext.mk₀.{w} f).postcomp Z (add_zero n))
  calc
    _ = (I.isoRightDerivedObj G n).hom ≫ ShortComplex.homologyMap θ ≫
        (homologyData.{w} Z J n).homologyIso.hom := by
      calc
        _ = (I.isoRightDerivedObj G n).hom ≫ (ShortComplex.homologyMap θ ≫
            ((J.isoRightDerivedObj G n).inv ≫
              ((J.isoRightDerivedObj G n).hom ≫
                (homologyData.{w} Z J n).homologyIso.hom))) :=
          (Category.assoc _ _ _).trans
            (congrArg (fun a ↦ (I.isoRightDerivedObj G n).hom ≫ a)
              (Category.assoc _ _ _))
        _ = _ := congrArg
          (fun a ↦ (I.isoRightDerivedObj G n).hom ≫ ShortComplex.homologyMap θ ≫ a) hcancel
    _ = ((I.isoRightDerivedObj G n).hom ≫ (homologyData.{w} Z I n).homologyIso.hom) ≫
        AddCommGrpCat.ofHom ((Ext.mk₀.{w} f).postcomp Z (add_zero n)) := by
      have hnat := congrArg (fun a ↦ (I.isoRightDerivedObj G n).hom ≫ a) hhom
      have hH := congrArg
        (fun a ↦ (I.isoRightDerivedObj G n).hom ≫
          (homologyData.{w} Z I n).homologyIso.hom ≫ a) hφH
      exact hnat.trans (hH.trans (Category.assoc _ _ _).symm)

end CategoryTheory.Abelian.ExtZeroResolution

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasInjectiveResolutions C]

/-- Higher native Ext is the right-derived functor of small degree-zero
Ext, with the Ext universe independent of the category's Hom universe. -/
def rightDerivedExtZeroIso (Z : C) (n : ℕ) :
    (extFunctorObj.{w} Z 0).rightDerived n ≅ extFunctorObj.{w} Z n :=
  NatIso.ofComponents
    (fun Y ↦ ExtZeroResolution.rightDerivedObjIso.{w} Z (injectiveResolution Y) n)
    (fun {Y Y'} f ↦ ExtZeroResolution.rightDerivedObjIso_naturality.{w} Z
      (injectiveResolution Y) (injectiveResolution Y') (f := f) n)

/-- The canonical small Ext comparison can be computed on any supplied
injective resolution. The resolution lift preserves its augmentation;
its coefficient map is the actual identity of the original object. -/
theorem rightDerivedExtZeroIso_app_eq_resolution (Z : C) {Y : C}
    (I : InjectiveResolution Y) (n : ℕ) :
    (rightDerivedExtZeroIso.{w} Z n).app Y =
      ExtZeroResolution.rightDerivedObjIso.{w} Z I n := by
  have h := ExtZeroResolution.rightDerivedObjIso_naturality.{w} Z I
    (injectiveResolution Y) (f := 𝟙 Y) n
  have hId : AddCommGrpCat.ofHom ((Ext.mk₀.{w} (𝟙 Y)).postcomp Z (add_zero n)) =
      𝟙 (AddCommGrpCat.of (Ext.{w} Z Y n)) := by
    ext x
    exact Ext.comp_mk₀_id x
  change ((extFunctorObj.{w} Z 0).rightDerived n).map (𝟙 Y) ≫
      (rightDerivedExtZeroIso.{w} Z n).hom.app Y =
    (ExtZeroResolution.rightDerivedObjIso.{w} Z I n).hom ≫ _ at h
  have hmap : ((extFunctorObj.{w} Z 0).rightDerived n).map (𝟙 Y) = 𝟙 _ :=
    ((extFunctorObj.{w} Z 0).rightDerived n).map_id Y
  have hs := (congrArg (fun a => a ≫ (rightDerivedExtZeroIso.{w} Z n).hom.app Y) hmap).trans
    (Category.id_comp ((rightDerivedExtZeroIso.{w} Z n).hom.app Y))
  have ht := (congrArg (fun a => (ExtZeroResolution.rightDerivedObjIso.{w} Z I n).hom ≫ a)
    hId).trans (Category.comp_id (ExtZeroResolution.rightDerivedObjIso.{w} Z I n).hom)
  exact Iso.ext (hs.symm.trans (h.trans ht))

end CategoryTheory.Abelian
