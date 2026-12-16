/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesLimitComparison
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesAdjunctionStructure
public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesFunctorComparison
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesAdjunction
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesAdjunctionStructure
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesFunctorComparison
public import MathlibExt.Algebra.Homology.HomologicalComplex.OpcyclesColimitComparison
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Nonzero integer cycles in unbounded and self-loop complexes

**Mathematical context.**
The ambient category is ModuleCat ℤ. The native differential J(a,b)=(b,0) on ℤ² defines an
unbounded integer complex and a PUnit self-loop complex. All cycles, incoming quotients and
mapped limits/colimits are the original native objects.

The assertions retain the original component equations and separate nonzero cycles from their
zero homology classes.

**Source:** Derived here from Mathlib’s native constructors and universal properties.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.SingleCyclesNilpotentInteger

private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev V := ModuleCat.of ℤ (ℤ × ℤ)

private abbrev first : Z ⟶ V := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
private abbrev second : Z ⟶ V := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
private abbrev differential : V ⟶ V :=
  ModuleCat.ofHom ((LinearMap.inl ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ ℤ))

private lemma differential_sq : differential ≫ differential = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma first_differential : first ≫ differential = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma second_differential : second ≫ differential = first := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma first_ne_zero : first ≠ 0 := by
  intro h
  have hx := congrArg (fun f : Z ⟶ V => f.hom (1 : ℤ)) h
  have h10 : (1 : ℤ) = 0 := congrArg Prod.fst hx
  exact one_ne_zero h10

private abbrev integerComplex : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun _ => V) (fun _ => differential) (fun _ => differential_sq)

private lemma integer_d (n : ℤ) : integerComplex.d n (n + 1) = differential :=
  CochainComplex.of_d _ _ n

private abbrev integerFromSingle (n : ℤ) :
    (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.up ℤ) n).obj Z ⟶
      integerComplex :=
  mkHomFromSingle (K := integerComplex) (j := n) first (fun k hk => by
    obtain rfl : k = n + 1 := hk.symm
    rw [integer_d]
    exact first_differential)

private abbrev integerCycle (n : ℤ) : Z ⟶ integerComplex.cycles n :=
  fromSingleCyclesEquiv (ModuleCat ℤ) (ComplexShape.up ℤ) n Z integerComplex
    (integerFromSingle n)

private lemma integerCycle_i (n : ℤ) : integerCycle n ≫ integerComplex.iCycles n = first := by
  simp only [integerCycle, integerFromSingle, fromSingleCyclesEquiv_apply_iCycles,
    mkHomFromSingle_f, Iso.inv_hom_id_assoc]

/-- **The actual complex has nonzero terms in every integer degree.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The actual complex has nonzero terms in every integer degree.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_term_nonzero (n : ℤ) : ¬ IsZero (integerComplex.X n) := by
  intro h
  apply first_ne_zero
  exact h.eq_of_tgt first 0

/-- **The original integer differential has its native first-coordinate output.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The original integer differential has its native first-coordinate output.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_differential_reader (n : ℤ) :
    (integerComplex.d n (n + 1)).hom ((2 : ℤ), 3) = (3, 0) := by
  rw [integer_d]
  rfl

/-- **The adjunction reads a nonzero original cycle in every integer degree.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The adjunction reads a nonzero original cycle in every integer degree.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_cycle_reader (n : ℤ) :
    (integerCycle n ≫ integerComplex.iCycles n).hom (2 : ℤ) = (2, 0) := by
  rw [integerCycle_i]
  rfl

/-- **The native cycle map is nonzero, rather than only having a nonzero term.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The native cycle map is nonzero, rather than only having a nonzero term.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_cycle_nonzero (n : ℤ) : integerCycle n ≠ 0 := by
  intro h
  apply first_ne_zero
  rw [← integerCycle_i n, h, CategoryTheory.Limits.zero_comp]

/-- **The same original cycle is the actual incoming boundary from degree `n-1`.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The same original cycle is the actual incoming boundary from degree `n-1`.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_cycle_is_boundary (n : ℤ) :
    second ≫ integerComplex.toCycles (n - 1) n = integerCycle n := by
  apply (cancel_mono (integerComplex.iCycles n)).1
  rw [Category.assoc, toCycles_i, integerCycle_i]
  have hd : integerComplex.d (n - 1) n = differential := by
    simpa only [sub_add_cancel] using integer_d (n - 1)
  rw [hd]
  exact second_differential

/-- **A nonzero actual cycle has zero native homology class in every integer degree.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
A nonzero actual cycle has zero native homology class in every integer degree.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_cycle_homology_zero (n : ℤ) :
    integerCycle n ≫ integerComplex.homologyπ n = 0 := by
  rw [← integer_cycle_is_boundary n, Category.assoc,
    toCycles_comp_homologyπ, CategoryTheory.Limits.comp_zero]

/-- **The second-coordinate map cannot be a lift through the actual cycle inclusion.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The second-coordinate map cannot be a lift through the actual cycle inclusion.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_second_not_cycle (n : ℤ) :
    ¬ ∃ g : Z ⟶ integerComplex.cycles n, g ≫ integerComplex.iCycles n = second := by
  rintro ⟨g, hg⟩
  have hz : second ≫ differential = 0 := by
    rw [← hg, ← integer_d n, Category.assoc, iCycles_d, CategoryTheory.Limits.comp_zero]
  exact first_ne_zero (second_differential.symm.trans hz)

private abbrev loopComplex :
    HomologicalComplex (ModuleCat ℤ) (ComplexShape.refl PUnit) where
  X _ := V
  d _ _ := differential
  shape i j hij := by
    cases i
    cases j
    exact False.elim (hij rfl)
  d_comp_d' _ _ _ _ _ := differential_sq

private abbrev loopFromSingle :
    (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).obj Z ⟶
      loopComplex :=
  mkHomFromSingle (K := loopComplex) (j := PUnit.unit) first
    (fun _ _ => first_differential)

private abbrev loopCycle : Z ⟶ loopComplex.cycles PUnit.unit :=
  fromSingleCyclesEquiv (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit Z
    loopComplex loopFromSingle

private lemma loopCycle_i : loopCycle ≫ loopComplex.iCycles PUnit.unit = first := by
  simp only [loopCycle, loopFromSingle, fromSingleCyclesEquiv_apply_iCycles,
    mkHomFromSingle_f, Iso.inv_hom_id_assoc]

private abbrev loopNegIso : loopComplex ≅ loopComplex where
  hom := -𝟙 _
  inv := -𝟙 _
  hom_inv_id := by
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]
  inv_hom_id := by
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp, neg_neg]

private lemma loopCycle_neg_i :
    (loopCycle ≫ cyclesMap loopNegIso.hom PUnit.unit) ≫
      loopComplex.iCycles PUnit.unit = -first := by
  rw [Category.assoc, cyclesMap_i, ← Category.assoc, loopCycle_i]
  change first ≫ (-𝟙 V) = -first
  rw [Preadditive.comp_neg, Category.comp_id]

/-- **A self-loop is permitted by the actual native shape.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
A self-loop is permitted by the actual native shape.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_relation : (ComplexShape.refl PUnit).Rel PUnit.unit PUnit.unit := rfl

/-- **The self-loop differential is genuinely nonzero.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The self-loop differential is genuinely nonzero.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_differential_nonzero : loopComplex.d PUnit.unit PUnit.unit ≠ 0 := by
  intro h
  apply first_ne_zero
  rw [← second_differential]
  change second ≫ loopComplex.d PUnit.unit PUnit.unit = 0
  rw [h, CategoryTheory.Limits.comp_zero]

/-- **Single-degree support alone cannot make the actual counit invertible for a self-loop.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
Single-degree support alone cannot make the actual counit invertible for a self-loop.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_support_does_not_make_counit_iso :
    (∀ j, j ≠ PUnit.unit → IsZero (loopComplex.X j)) ∧
      ¬ IsIso ((singleCyclesAdjunction (ModuleCat ℤ) (ComplexShape.refl PUnit)
        PUnit.unit).counit.app loopComplex) := by
  constructor
  · intro j hj
    exact False.elim (hj (Subsingleton.elim _ _))
  · intro h
    have hd := ((singleCyclesAdjunction_counit_isIso_iff (ModuleCat ℤ)
      (ComplexShape.refl PUnit) PUnit.unit loopComplex).mp h).1
    have hi : (ComplexShape.refl PUnit).next PUnit.unit = PUnit.unit :=
      Subsingleton.elim _ _
    rw [hi] at hd
    exact loop_differential_nonzero hd

/-- **The original self-loop cycle retains the first-coordinate coefficient.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The original self-loop cycle retains the first-coordinate coefficient.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_cycle_reader :
    (loopCycle ≫ loopComplex.iCycles PUnit.unit).hom (2 : ℤ) = (2, 0) := by
  rw [loopCycle_i]
  rfl

/-- **The actual self-loop cycle object contains a nonzero native cycle map.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The actual self-loop cycle object contains a nonzero native cycle map.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_cycle_nonzero : loopCycle ≠ 0 := by
  intro h
  apply first_ne_zero
  rw [← loopCycle_i, h, CategoryTheory.Limits.zero_comp]

/-- **The original self-loop cycle is nevertheless a native boundary.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The original self-loop cycle is nevertheless a native boundary.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_cycle_is_boundary :
    second ≫ loopComplex.toCycles PUnit.unit PUnit.unit = loopCycle := by
  apply (cancel_mono (loopComplex.iCycles PUnit.unit)).1
  rw [Category.assoc, toCycles_i, loopCycle_i]
  exact second_differential

/-- **The native class projection detects that nonzero cycle as a boundary.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The native class projection detects that nonzero cycle as a boundary.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_cycle_homology_zero : loopCycle ≫ loopComplex.homologyπ PUnit.unit = 0 := by
  rw [← loop_cycle_is_boundary, Category.assoc, toCycles_comp_homologyπ,
    CategoryTheory.Limits.comp_zero]

/-- **The ring unit $-1$ sends coefficient two to its additive inverse on the same cycle.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The ring unit $-1$ sends coefficient two to its additive inverse on the same cycle.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
Here the ring unit $-1\in\mathbb Z$ acts by the actual complex map $-\mathrm{id}_K$.
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_unit_cycle_reader :
    ((loopCycle ≫ cyclesMap loopNegIso.hom PUnit.unit) ≫
      loopComplex.iCycles PUnit.unit).hom (2 : ℤ) = (-2, 0) := by
  rw [loopCycle_neg_i]
  rfl

/-- **The inverse ring unit $-1$ returns the original coefficient on the original cycle.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The inverse ring unit $-1$ returns the original coefficient on the original cycle.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
Here the ring unit $-1\in\mathbb Z$ acts by the actual complex map $-\mathrm{id}_K$.
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_unit_inverse_reader :
    (((loopCycle ≫ cyclesMap loopNegIso.hom PUnit.unit) ≫
      cyclesMap loopNegIso.inv PUnit.unit) ≫
      loopComplex.iCycles PUnit.unit).hom (2 : ℤ) = (2, 0) := by
  have h : (loopCycle ≫ cyclesMap loopNegIso.hom PUnit.unit) ≫
      cyclesMap loopNegIso.inv PUnit.unit = loopCycle := by
    rw [Category.assoc, ← cyclesMap_comp, loopNegIso.hom_inv_id, cyclesMap_id,
      Category.comp_id]
  rw [h]
  exact loop_cycle_reader

private abbrev loopPairDiagram :
    Discrete Bool ⥤ HomologicalComplex (ModuleCat ℤ) (ComplexShape.refl PUnit) :=
  Discrete.functor (fun _ : Bool => loopComplex)

private abbrev pairWeight (b : Bool) : Z ⟶ Z :=
  ((if b then 2 else 3) : ℕ) • (𝟙 Z)

private abbrev loopPairCone : Cone loopPairDiagram :=
  Fan.mk
    ((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).obj Z)
    (fun b =>
      (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).map
          (pairWeight b) ≫ loopFromSingle)

private abbrev loopPairFromSingle := limit.lift loopPairDiagram loopPairCone

private abbrev loopPairCycle : Z ⟶ (limit loopPairDiagram).cycles PUnit.unit :=
  fromSingleCyclesEquiv (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit Z
    (limit loopPairDiagram) loopPairFromSingle

private abbrev loopPairCyclesIso :=
  cyclesLimitIso (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit loopPairDiagram

private lemma loopPairCycle_projection (b : Bool) :
    ((loopPairCycle ≫ loopPairCyclesIso.hom) ≫
      limit.π (loopPairDiagram ⋙ cyclesFunctor (ModuleCat ℤ)
        (ComplexShape.refl PUnit) PUnit.unit) ⟨b⟩) ≫
      loopComplex.iCycles PUnit.unit = pairWeight b ≫ first := by
  simp only [Category.assoc]
  rw [cyclesLimitIso_hom_π_iCycles]
  rw [← Category.assoc, fromSingleCyclesEquiv_apply_iCycles,
    Category.assoc, ← HomologicalComplex.comp_f, limit.lift_π]
  change (singleObjXSelf (ComplexShape.refl PUnit) PUnit.unit Z).inv ≫
    ((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).map
      (pairWeight b) ≫ loopFromSingle).f PUnit.unit = _
  rw [HomologicalComplex.comp_f, single_map_f_self, mkHomFromSingle_f]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **The actual comparison reads coefficient two in the first factor of a chosen limit.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The actual comparison reads coefficient two in the first factor of a chosen limit.
The actual two-factor diagram has different coefficient maps two and three; its chosen limit or
colimit uses the displayed native comparison.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_pair_first_reader :
    (((loopPairCycle ≫ loopPairCyclesIso.hom) ≫
      limit.π (loopPairDiagram ⋙ cyclesFunctor (ModuleCat ℤ)
        (ComplexShape.refl PUnit) PUnit.unit) ⟨true⟩) ≫
      loopComplex.iCycles PUnit.unit).hom (1 : ℤ) = (2, 0) := by
  rw [loopPairCycle_projection]
  rfl

/-- **The same original comparison reads coefficient three in the second factor.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The same original comparison reads coefficient three in the second factor.
The actual two-factor diagram has different coefficient maps two and three; its chosen limit or
colimit uses the displayed native comparison.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_pair_second_reader :
    (((loopPairCycle ≫ loopPairCyclesIso.hom) ≫
      limit.π (loopPairDiagram ⋙ cyclesFunctor (ModuleCat ℤ)
        (ComplexShape.refl PUnit) PUnit.unit) ⟨false⟩) ≫
      loopComplex.iCycles PUnit.unit).hom (1 : ℤ) = (3, 0) := by
  rw [loopPairCycle_projection]
  rfl

/-- **Omitting the second cycle factor changes the same computed comparison.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
Omitting the second cycle factor changes the same computed comparison.
The actual two-factor diagram has different coefficient maps two and three; its chosen limit or
colimit uses the displayed native comparison.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_pair_second_nonzero :
    ((loopPairCycle ≫ loopPairCyclesIso.hom) ≫
      limit.π (loopPairDiagram ⋙ cyclesFunctor (ModuleCat ℤ)
        (ComplexShape.refl PUnit) PUnit.unit) ⟨false⟩) ≠ 0 := by
  intro h
  have hx := congrArg
    (fun f => (f ≫ loopComplex.iCycles PUnit.unit).hom (1 : ℤ)) h
  rw [loop_pair_second_reader, CategoryTheory.Limits.zero_comp] at hx
  have h30 : (3 : ℤ) = 0 := congrArg Prod.fst hx
  exact (by decide : (3 : ℤ) ≠ 0) h30

private abbrev liftedFunctor : ModuleCat.{0} ℤ ⥤ ModuleCat.{1} ℤ :=
  ModuleCat.uliftFunctor.{1, 0} ℤ

private abbrev liftedLoop :=
  (liftedFunctor.mapHomologicalComplex (ComplexShape.refl PUnit)).obj loopComplex

/-- **A genuinely different module universe keeps the original nonzero cycle coordinate.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
A genuinely different module universe keeps the original nonzero cycle coordinate.
The native universe-lift functor sends `ModuleCat.{0} ℤ` to `ModuleCat.{1} ℤ`; preservation is
earned from its native instances.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem lifted_loop_cycle_reader :
    ((liftedFunctor.map loopCycle ≫
      liftedFunctor.cyclesComparison (ComplexShape.refl PUnit) PUnit.unit loopComplex) ≫
      liftedLoop.iCycles PUnit.unit).hom (ULift.up (2 : ℤ)) =
      ULift.up ((2 : ℤ), 0) := by
  rw [Category.assoc, Functor.cyclesComparison_iCycles,
    ← liftedFunctor.map_comp, loopCycle_i]
  rfl

/-- **Native finite-limit preservation earns the comparison isomorphism in that universe.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
Native finite-limit preservation earns the comparison isomorphism in that universe.
The native universe-lift functor sends `ModuleCat.{0} ℤ` to `ModuleCat.{1} ℤ`; preservation is
earned from its native instances.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem lifted_loop_comparison_isIso :
    IsIso (liftedFunctor.cyclesComparison (ComplexShape.refl PUnit)
      PUnit.unit loopComplex) :=
  liftedFunctor.cyclesComparison_isIso_of_preservesKernel
    (ComplexShape.refl PUnit) PUnit.unit loopComplex

/-- **The actual inverse returns coefficient two to the original lifted cycle inclusion.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The actual inverse returns coefficient two to the original lifted cycle inclusion.
The native universe-lift functor sends `ModuleCat.{0} ℤ` to `ModuleCat.{1} ℤ`; preservation is
earned from its native instances.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem lifted_loop_inverse_reader :
    letI : IsIso (liftedFunctor.cyclesComparison (ComplexShape.refl PUnit)
      PUnit.unit loopComplex) := lifted_loop_comparison_isIso
    (((liftedFunctor.map loopCycle ≫
      liftedFunctor.cyclesComparison (ComplexShape.refl PUnit) PUnit.unit loopComplex) ≫
      inv (liftedFunctor.cyclesComparison (ComplexShape.refl PUnit) PUnit.unit loopComplex)) ≫
      liftedFunctor.map (loopComplex.iCycles PUnit.unit)).hom (ULift.up (2 : ℤ)) =
      ULift.up ((2 : ℤ), 0) := by
  letI := lifted_loop_comparison_isIso
  simp only [Category.assoc]
  rw [IsIso.hom_inv_id_assoc, ← liftedFunctor.map_comp, loopCycle_i]
  rfl

private abbrev quotient : V ⟶ Z := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
private abbrev badQuotient : V ⟶ Z := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)

private lemma differential_quotient : differential ≫ quotient = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma differential_badQuotient : differential ≫ badQuotient = quotient := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

private lemma quotient_ne_zero : quotient ≠ 0 := by
  intro h
  have hx := congrArg (fun f : V ⟶ Z => f.hom ((0 : ℤ), 1)) h
  have h10 : (1 : ℤ) = 0 := hx
  exact one_ne_zero h10

private abbrev integerToSingle (n : ℤ) :
    integerComplex ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.up ℤ) n).obj Z :=
  mkHomToSingle (K := integerComplex) (j := n) quotient (fun j hj => by
    have hn : j + 1 = n := hj
    rw [← hn, integer_d]
    exact differential_quotient)

private abbrev integerOpcycle (n : ℤ) : integerComplex.opcycles n ⟶ Z :=
  (toSingleOpcyclesEquiv (ModuleCat ℤ) (ComplexShape.up ℤ) n integerComplex Z).symm
    (integerToSingle n)

private lemma integer_pOpcycle (n : ℤ) :
    integerComplex.pOpcycles n ≫ integerOpcycle n = quotient := by
  simp only [integerOpcycle, integerToSingle, pOpcycles_toSingleOpcyclesEquiv_symm,
    mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The original incoming quotient keeps the second coordinate in every integer degree.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The original incoming quotient keeps the second coordinate in every integer degree.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_opcycle_reader (n : ℤ) :
    (integerComplex.pOpcycles n ≫ integerOpcycle n).hom ((0 : ℤ), 2) = 2 := by
  rw [integer_pOpcycle]
  rfl

/-- **The first coordinate is killed by the same original incoming quotient.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The first coordinate is killed by the same original incoming quotient.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_opcycle_boundary_reader (n : ℤ) :
    (integerComplex.pOpcycles n ≫ integerOpcycle n).hom ((2 : ℤ), 0) = 0 := by
  rw [integer_pOpcycle]
  rfl

/-- **The original integer incoming quotient is genuinely nonzero.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The original integer incoming quotient is genuinely nonzero.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_opcycle_nonzero (n : ℤ) : integerOpcycle n ≠ 0 := by
  intro h
  apply quotient_ne_zero
  rw [← integer_pOpcycle n, h, CategoryTheory.Limits.comp_zero]

/-- **The first-coordinate map cannot descend through the actual incoming quotient.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The first-coordinate map cannot descend through the actual incoming quotient.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem integer_badQuotient_no_descent (n : ℤ) :
    ¬ ∃ g : integerComplex.opcycles n ⟶ Z,
      integerComplex.pOpcycles n ≫ g = badQuotient := by
  rintro ⟨g, hg⟩
  have hd : integerComplex.d (n - 1) n = differential := by
    simpa only [sub_add_cancel] using integer_d (n - 1)
  have hz : differential ≫ badQuotient = 0 := by
    rw [← hg, ← hd, ← Category.assoc, d_pOpcycles, CategoryTheory.Limits.zero_comp]
  exact quotient_ne_zero (differential_badQuotient.symm.trans hz)

private abbrev loopToSingle :
    loopComplex ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).obj Z :=
  mkHomToSingle (K := loopComplex) (j := PUnit.unit) quotient
    (fun _ _ => differential_quotient)

private abbrev loopOpcycle : loopComplex.opcycles PUnit.unit ⟶ Z :=
  (toSingleOpcyclesEquiv (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit
    loopComplex Z).symm loopToSingle

private lemma loop_pOpcycle : loopComplex.pOpcycles PUnit.unit ≫ loopOpcycle = quotient := by
  simp only [loopOpcycle, loopToSingle, pOpcycles_toSingleOpcyclesEquiv_symm,
    mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The same self-loop retains a nonzero class in the original incoming quotient.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The same self-loop retains a nonzero class in the original incoming quotient.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_opcycle_reader :
    (loopComplex.pOpcycles PUnit.unit ≫ loopOpcycle).hom ((0 : ℤ), 2) = 2 := by
  rw [loop_pOpcycle]
  rfl

/-- **The original self-loop incoming quotient is nonzero.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The original self-loop incoming quotient is nonzero.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_opcycle_nonzero : loopOpcycle ≠ 0 := by
  intro h
  apply quotient_ne_zero
  rw [← loop_pOpcycle, h, CategoryTheory.Limits.comp_zero]

/-- **The actual incoming unit cannot be invertible for this nonzero self-loop differential.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The actual incoming unit cannot be invertible for this nonzero self-loop differential.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_opcycles_unit_not_isIso :
    ¬ IsIso ((opcyclesSingleAdjunction (ModuleCat ℤ) (ComplexShape.refl PUnit)
      PUnit.unit).unit.app loopComplex) := by
  intro h
  have hd := ((opcyclesSingleAdjunction_unit_isIso_iff (ModuleCat ℤ)
    (ComplexShape.refl PUnit) PUnit.unit loopComplex).mp h).1
  have hi : (ComplexShape.refl PUnit).prev PUnit.unit = PUnit.unit :=
    Subsingleton.elim _ _
  rw [hi] at hd
  exact loop_differential_nonzero hd

/-- **The actual higher-universe incoming comparison keeps the original quotient coordinate.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The actual higher-universe incoming comparison keeps the original quotient coordinate.
The native universe-lift functor sends `ModuleCat.{0} ℤ` to `ModuleCat.{1} ℤ`; preservation is
earned from its native instances.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem lifted_loop_opcycle_reader :
    ((liftedLoop.pOpcycles PUnit.unit ≫
      liftedFunctor.opcyclesComparison (ComplexShape.refl PUnit) PUnit.unit loopComplex) ≫
      liftedFunctor.map loopOpcycle).hom (ULift.up ((0 : ℤ), 2)) = ULift.up (2 : ℤ) := by
  rw [Functor.pOpcycles_opcyclesComparison,
    ← liftedFunctor.map_comp, loop_pOpcycle]
  rfl

/-- **Native cokernel preservation earns the original higher-universe incoming comparison Iso.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
Native cokernel preservation earns the original higher-universe incoming comparison Iso.
The native universe-lift functor sends `ModuleCat.{0} ℤ` to `ModuleCat.{1} ℤ`; preservation is
earned from its native instances.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem lifted_loop_opcycle_comparison_isIso :
    IsIso (liftedFunctor.opcyclesComparison (ComplexShape.refl PUnit)
      PUnit.unit loopComplex) :=
  liftedFunctor.opcyclesComparison_isIso_of_preservesCokernel
    (ComplexShape.refl PUnit) PUnit.unit loopComplex

private abbrev loopPairCocone : Cocone loopPairDiagram :=
  Cofan.mk
    ((HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).obj Z)
    (fun b => loopToSingle ≫
      (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).map
        (pairWeight b))

private abbrev loopPairToSingle := colimit.desc loopPairDiagram loopPairCocone

private abbrev loopPairOpcycle : (colimit loopPairDiagram).opcycles PUnit.unit ⟶ Z :=
  (toSingleOpcyclesEquiv (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit
    (colimit loopPairDiagram) Z).symm loopPairToSingle

private abbrev loopPairOpcyclesIso :=
  opcyclesColimitIso (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit loopPairDiagram

private lemma loopPairOpcycle_inclusion (b : Bool) :
    loopComplex.pOpcycles PUnit.unit ≫
      colimit.ι (loopPairDiagram ⋙ opcyclesFunctor (ModuleCat ℤ)
        (ComplexShape.refl PUnit) PUnit.unit) ⟨b⟩ ≫
      loopPairOpcyclesIso.inv ≫ loopPairOpcycle = quotient ≫ pairWeight b := by
  have hι := congrArg (fun f => f ≫ loopPairOpcycle)
    (pOpcycles_opcyclesColimitIso_ι_inv (ModuleCat ℤ) (ComplexShape.refl PUnit)
      PUnit.unit loopPairDiagram ⟨b⟩)
  simp only [Category.assoc] at hι
  rw [hι, pOpcycles_toSingleOpcyclesEquiv_symm,
    ← Category.assoc, ← HomologicalComplex.comp_f, colimit.ι_desc]
  change (loopToSingle ≫
    (HomologicalComplex.single (ModuleCat ℤ) (ComplexShape.refl PUnit) PUnit.unit).map
      (pairWeight b)).f PUnit.unit ≫
      (singleObjXSelf (ComplexShape.refl PUnit) PUnit.unit Z).hom = _
  rw [HomologicalComplex.comp_f, mkHomToSingle_f, single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The first original incoming quotient keeps coefficient two through the actual colimit
Iso.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The first original incoming quotient keeps coefficient two through the actual colimit Iso.
The actual two-factor diagram has different coefficient maps two and three; its chosen limit or
colimit uses the displayed native comparison.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_copair_first_reader :
    (loopComplex.pOpcycles PUnit.unit ≫
      colimit.ι (loopPairDiagram ⋙ opcyclesFunctor (ModuleCat ℤ)
        (ComplexShape.refl PUnit) PUnit.unit) ⟨true⟩ ≫
      loopPairOpcyclesIso.inv ≫ loopPairOpcycle).hom ((0 : ℤ), 1) = 2 := by
  rw [loopPairOpcycle_inclusion]
  rfl

/-- **The second original incoming quotient retains its different coefficient three.**
Over ℤ, take V=ℤ² and J(a,b)=(b,0). K is the native integer or PUnit self-loop complex. Z_i
K=ker J and Q_i K=coker J are its native cycles and opcycles.
The second original incoming quotient retains its different coefficient three.
The actual two-factor diagram has different coefficient maps two and three; its chosen limit or
colimit uses the displayed native comparison.
\[ J(a,b)=(b,0),\qquad J^2=0 \]
**Source:** Derived here from the defined native integer and self-loop complexes.
-/
theorem loop_copair_second_reader :
    (loopComplex.pOpcycles PUnit.unit ≫
      colimit.ι (loopPairDiagram ⋙ opcyclesFunctor (ModuleCat ℤ)
        (ComplexShape.refl PUnit) PUnit.unit) ⟨false⟩ ≫
      loopPairOpcyclesIso.inv ≫ loopPairOpcycle).hom ((0 : ℤ), 1) = 3 := by
  rw [loopPairOpcycle_inclusion]
  rfl

end MathlibExtTest.SingleCyclesNilpotentInteger
