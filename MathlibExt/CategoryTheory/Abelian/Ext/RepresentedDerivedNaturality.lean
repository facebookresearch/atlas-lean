/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.RepresentedPositiveSource

/-!
# Derived-Hom naturality in represented transformations

The ordinary additive Yoneda map of $\eta:G\to H$ is $W\to Z$. Its native Ext source map and
the actual derived natural transformation commute with the canonical derived-Hom comparisons.
In positive degrees this follows from actual resolution cycles, native homology-map naturality
and surjectivity of the published Ext cycle presentation. Degree zero uses the actual derived
unit. The coefficient functors need no flatness, exactness or projectivity hypothesis.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace CategoryTheory.AdditiveHomRepresentation

variable {C : Type u} [Category.{v} C] [Abelian C]
  [EnoughInjectives C] [HasExt.{w} C]
  {Z W : C} {G H : C ⥤ AddCommGrpCat.{w}} [G.Additive] [H.Additive]
  (ρ : AdditiveHomRepresentation Z G) (σ : AdditiveHomRepresentation W H)

private theorem ab_class_of_middle
    {S T : ShortComplex AddCommGrpCat.{w}} (φ : S ⟶ T)
    (x : S.g.hom.ker) (y : T.g.hom.ker) (hxy : φ.τ₂ x.val = y.val) :
    ShortComplex.homologyMap φ (S.homologyπ (S.abCyclesIso.inv x)) =
      T.homologyπ (T.abCyclesIso.inv y) := by
  have hc : ShortComplex.cyclesMap φ (S.abCyclesIso.inv x) = T.abCyclesIso.inv y := by
    apply (AddCommGrpCat.mono_iff_injective T.iCycles).mp inferInstance
    have hφ := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) (S.abCyclesIso.inv x)
    exact hφ.trans ((congrArg φ.τ₂ (S.abCyclesIso_inv_apply_iCycles x)).trans
      (hxy.trans (T.abCyclesIso_inv_apply_iCycles y).symm))
  have hp := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ)
    (S.abCyclesIso.inv x)
  exact hp.trans (congrArg T.homologyπ hc)

/-- The actual derived natural transformation maps the positive cycle class to the class obtained
from the native representing-map precomposition. This is proved on raw cycles, not assumed. -/
theorem sourcePositiveCycleClass_transformation (η : G ⟶ H) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    (NatTrans.rightDerived η (n + 1)).app Q
        (Abelian.resolvedPositiveCycleClass G Q n z) =
      Abelian.resolvedPositiveCycleClass H Q n
        (ρ.sourcePositiveCycleMap σ (ρ.representingMap σ η) Q n z) := by
  let R := injectiveResolution Q
  let K : CochainComplex AddCommGrpCat.{w} ℕ := (G.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let L : CochainComplex AddCommGrpCat.{w} ℕ := (H.mapHomologicalComplex (.up ℕ)).obj R.cocomplex
  let β : K ⟶ L := (NatTrans.mapHomologicalComplex η (.up ℕ)).app R.cocomplex
  let q := n + 1
  let EK : K.sc q ≅ K.sc' n (n + 1) (n + 2) :=
    K.isoSc' n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ q)
  let EL : L.sc q ≅ L.sc' n (n + 1) (n + 2) :=
    L.isoSc' n (n + 1) (n + 2) (CochainComplex.prev_nat_succ n) (CochainComplex.next ℕ q)
  let z' := ρ.sourcePositiveCycleMap σ (ρ.representingMap σ η) Q n z
  obtain ⟨x, hx, hclass⟩ := ShortComplex.ab_cycle_transport_inv EK z
  obtain ⟨y, hy, hclass'⟩ := ShortComplex.ab_cycle_transport_inv EL z'
  change x.val = z.val at hx
  change y.val = z'.val at hy
  let φ := (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{w} (.up ℕ) q).map β
  have hm : φ.τ₂ x.val = y.val := by
    change η.app (R.cocomplex.X q) x.val = y.val
    rw [hx, hy]
    exact (ρ.sourcePositiveCycleMap_transformation σ η Q n z).symm
  have hh := ab_class_of_middle φ x y hm
  change HomologicalComplex.homologyMap β q ((K.sc q).homologyπ ((K.sc q).abCyclesIso.inv x)) =
    (L.sc q).homologyπ ((L.sc q).abCyclesIso.inv y) at hh
  have hH : HomologicalComplex.homologyMap β q
      ((ShortComplex.homologyMapIso EK).inv
        ((K.sc' n (n + 1) (n + 2)).homologyπ
          ((K.sc' n (n + 1) (n + 2)).abCyclesIso.inv z))) =
    (ShortComplex.homologyMapIso EL).inv
      ((L.sc' n (n + 1) (n + 2)).homologyπ
        ((L.sc' n (n + 1) (n + 2)).abCyclesIso.inv z')) := by
    rw [← hclass, ← hclass']
    exact hh
  let cK := (ShortComplex.homologyMapIso EK).inv
    ((K.sc' n (n + 1) (n + 2)).homologyπ
      ((K.sc' n (n + 1) (n + 2)).abCyclesIso.inv z))
  let cL := (ShortComplex.homologyMapIso EL).inv
    ((L.sc' n (n + 1) (n + 2)).homologyπ
      ((L.sc' n (n + 1) (n + 2)).abCyclesIso.inv z'))
  change (NatTrans.rightDerived η q).app Q ((R.isoRightDerivedObj G q).inv cK) =
    (R.isoRightDerivedObj H q).inv cL
  rw [R.rightDerived_app_eq η q]
  change (R.isoRightDerivedObj H q).inv
      (HomologicalComplex.homologyMap β q
        ((R.isoRightDerivedObj G q).hom ((R.isoRightDerivedObj G q).inv cK))) = _
  have hcK : (R.isoRightDerivedObj G q).hom ((R.isoRightDerivedObj G q).inv cK) = cK := by
    simpa using ConcreteCategory.congr_hom (R.isoRightDerivedObj G q).inv_hom_id cK
  rw [hcK]
  exact congrArg (R.isoRightDerivedObj H q).inv hH

/-- In every positive degree the canonical derived-Hom comparison commutes with the native
representing-map Ext transformation and the actual derived natural transformation. -/
theorem comparison_transformation_succ (η : G ⟶ H) (Q : C) (n : ℕ)
    (x : Abelian.Ext.{w} Z Q (n + 1)) :
    σ.comparison Q (n + 1) ((ρ.extTransformation σ η (n + 1)).app Q x) =
      (NatTrans.rightDerived η (n + 1)).app Q (ρ.comparison Q (n + 1) x) := by
  obtain ⟨z, rfl⟩ := ρ.positive_class_surjective Q n x
  rw [extTransformation_apply,
    ← ρ.sourcePositiveCycleMap_extMk σ (ρ.representingMap σ η) Q n z,
    σ.comparison_cycle, ρ.comparison_cycle]
  exact (ρ.sourcePositiveCycleClass_transformation σ η Q n z).symm

/-- Degree zero has the same naturality, through the actual native derived unit and ordinary
Hom values. No finite-limit preservation hypothesis is needed here. -/
theorem comparison_transformation_zero (η : G ⟶ H) (Q : C)
    (x : Abelian.Ext.{w} Z Q 0) :
    σ.comparison Q 0 ((ρ.extTransformation σ η 0).app Q x) =
      (NatTrans.rightDerived η 0).app Q (ρ.comparison Q 0 x) := by
  obtain ⟨f, rfl⟩ := (Abelian.Ext.mk₀_bijective Z Q).surjective x
  rw [extTransformation_apply, Abelian.Ext.mk₀_comp_mk₀,
    σ.comparison_zero_mk₀, ρ.comparison_zero_mk₀]
  rw [← ρ.representingMap_apply σ η Q f]
  exact ConcreteCategory.congr_hom (NatTrans.toRightDerivedZero_naturality η Q) (ρ.equiv Q f)

/-- Native Ext/Yoneda and the derived natural transformation commute with the canonical
derived-Hom comparisons in every degree. -/
theorem comparison_transformation_apply (η : G ⟶ H) (Q : C) (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    σ.comparison Q n ((ρ.extTransformation σ η n).app Q x) =
      (NatTrans.rightDerived η n).app Q (ρ.comparison Q n x) := by
  cases n with
  | zero => exact ρ.comparison_transformation_zero σ η Q x
  | succ n => exact ρ.comparison_transformation_succ σ η Q n x

/-- The preceding component equations are the natural-transformation square of canonical
derived-Hom comparisons. -/
theorem comparison_transformation (η : G ⟶ H) (n : ℕ) :
    ρ.extTransformation σ η n ≫ (σ.comparisonIso n).hom =
      (ρ.comparisonIso n).hom ≫ NatTrans.rightDerived η n := by
  apply NatTrans.ext
  funext Q
  apply AddCommGrpCat.ext
  intro x
  exact ρ.comparison_transformation_apply σ η Q n x

/-- The actual derived transformation is recovered from the native Ext source map and the
constructed comparison isomorphisms. -/
theorem rightDerived_eq_comparison_transport (η : G ⟶ H) (n : ℕ) :
    NatTrans.rightDerived η n =
      (ρ.comparisonIso n).inv ≫ ρ.extTransformation σ η n ≫ (σ.comparisonIso n).hom := by
  apply (cancel_epi (ρ.comparisonIso n).hom).mp
  rw [← Category.assoc, Iso.hom_inv_id_assoc]
  exact (ρ.comparison_transformation σ η n).symm

/-- A supplied source map uses its actual represented transformation and the native Ext map. -/
theorem comparison_source_map (a : W ⟶ Z) (Q : C) (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    σ.comparison Q n ((((Abelian.extFunctor.{w} n).map a.op).app Q) x) =
      (NatTrans.rightDerived (ρ.sourceTransformation σ a) n).app Q (ρ.comparison Q n x) := by
  rw [← ρ.extTransformation_source σ a n]
  exact ρ.comparison_transformation_apply σ _ Q n x

/-- The source-transformed raw cycle class has the same actual derived natural-transformation
value for every supplied source map. -/
theorem sourcePositiveCycleClass_source (a : W ⟶ Z) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n) :
    (NatTrans.rightDerived (ρ.sourceTransformation σ a) (n + 1)).app Q
        (Abelian.resolvedPositiveCycleClass G Q n z) =
      Abelian.resolvedPositiveCycleClass H Q n (ρ.sourcePositiveCycleMap σ a Q n z) := by
  have h := ρ.sourcePositiveCycleClass_transformation σ (ρ.sourceTransformation σ a) Q n z
  rw [ρ.representingMap_sourceTransformation σ] at h
  exact h

/-- Actual incoming boundaries remain zero after the represented derived transformation. -/
theorem sourcePositiveCycleClass_boundary (η : G ⟶ H) (Q : C) (n : ℕ)
    (z : Abelian.resolvedPositiveCycles G Q n)
    (t : G.obj ((injectiveResolution Q).cocomplex.X n))
    (ht : G.map ((injectiveResolution Q).cocomplex.d n (n + 1)) t = z.val) :
    Abelian.resolvedPositiveCycleClass H Q n
      (ρ.sourcePositiveCycleMap σ (ρ.representingMap σ η) Q n z) = 0 := by
  rw [← ρ.sourcePositiveCycleClass_transformation σ η Q n z]
  rw [(Abelian.resolvedPositiveCycleClass_eq_zero_iff Z G ρ.equiv
    (fun f x => ρ.naturality f x) Q n z).2 ⟨t, ht⟩, map_zero]

/-- Simultaneous source-transformation and coefficient naturality use the actual coefficient
map of the target derived functor. -/
theorem comparison_two_sided (η : G ⟶ H) {Q Q' : C} (f : Q ⟶ Q') (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    σ.comparison Q' n ((ρ.extTransformation σ η n).app Q'
        (x.comp (Abelian.Ext.mk₀ f) (add_zero n))) =
      (H.rightDerived n).map f
        ((NatTrans.rightDerived η n).app Q (ρ.comparison Q n x)) := by
  rw [extTransformation_coefficient, σ.comparison_coefficient,
    ρ.comparison_transformation_apply]

/-- The simultaneous source/coefficient square can equally be read in the original source
derived functor before applying the natural transformation. -/
theorem comparison_two_sided_source (η : G ⟶ H) {Q Q' : C} (f : Q ⟶ Q') (n : ℕ)
    (x : Abelian.Ext.{w} Z Q n) :
    σ.comparison Q' n ((ρ.extTransformation σ η n).app Q'
        (x.comp (Abelian.Ext.mk₀ f) (add_zero n))) =
      (NatTrans.rightDerived η n).app Q'
        ((G.rightDerived n).map f (ρ.comparison Q n x)) := by
  rw [comparison_transformation_apply, ρ.comparison_coefficient]

end CategoryTheory.AdditiveHomRepresentation
