/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.MapHomologyLeftExact
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
meta import Lean.Elab.Tactic.Omega

/-!
# Left-exact comparison in the first retained cohomology degree

A left-exact additive functor preserves the actual cycles kernel. If the
incoming differential is zero, the two homology projections are
isomorphisms, so its genuine forward homology comparison is an
isomorphism. In particular this holds in the first degree of a complex
supported in degrees at least `n`.

The smart projection `K → τ≥n K` is an isomorphism on cohomology in degree
`n`. The actual mapped projection followed by the first-degree comparison
and this cohomology isomorphism gives exactly the original forward
homology comparison. This is an equality of the constructed maps, with
no preservation of cokernels or projectivity assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
  (S : ShortComplex C)

/-- With no incoming differential, the actual left-exact homology edge is invertible. -/
theorem isIso_leftExactHomologyEdge_of_f_eq_zero (hf : S.f = 0) :
    IsIso (leftExactHomologyEdge F S) := by
  letI := S.isIso_homologyπ hf
  letI := (S.map F).isIso_homologyπ (by simp only [ShortComplex.map_f, hf, F.map_zero])
  exact IsIso.of_isIso_fac_left (leftExactHomologyEdge_characteristic F S)

/-- The first-degree isomorphism retains the original cycles comparison characteristic. -/
def leftExactFirstDegreeIso (hf : S.f = 0) : (S.map F).homology ≅ F.obj S.homology := by
  letI := isIso_leftExactHomologyEdge_of_f_eq_zero F S hf
  exact asIso (leftExactHomologyEdge F S)

@[simp]
theorem leftExactFirstDegreeIso_hom (hf : S.f = 0) :
    (leftExactFirstDegreeIso F S hf).hom = leftExactHomologyEdge F S := rfl

theorem leftExactFirstDegreeIso_characteristic (hf : S.f = 0) :
    (S.map F).homologyπ ≫ (leftExactFirstDegreeIso F S hf).hom =
      leftExactCyclesComparison F S ≫ F.map S.homologyπ :=
  leftExactHomologyEdge_characteristic F S

end CategoryTheory.ShortComplex

namespace CochainComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

theorem isIso_leftExactHomologyEdge_firstDegree (K : CochainComplex C ℤ) (n : ℤ)
    [K.IsStrictlyGE n] :
    IsIso (HomologicalComplex.leftExactHomologyEdge (ComplexShape.up ℤ) F K n) := by
  have hzero : IsZero ((K.sc n).X₁) := by
    with_unfolding_all exact
      CochainComplex.isZero_of_isStrictlyGE K n (n - 1) (by omega)
  have hf : (K.sc n).f = 0 := hzero.eq_of_src _ _
  with_unfolding_all exact
    CategoryTheory.ShortComplex.isIso_leftExactHomologyEdge_of_f_eq_zero F (K.sc n) hf

/-- The genuine first-degree homology comparison, with its original morphism. -/
def leftExactFirstRetainedDegreeIso (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ≅ F.obj (K.homology n) := by
  letI := isIso_leftExactHomologyEdge_firstDegree F K n
  exact asIso (HomologicalComplex.leftExactHomologyEdge (ComplexShape.up ℤ) F K n)

@[simp]
theorem leftExactFirstRetainedDegreeIso_hom (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    (leftExactFirstRetainedDegreeIso F K n).hom =
      HomologicalComplex.leftExactHomologyEdge (ComplexShape.up ℤ) F K n := rfl

/-- Naturality retains the actual coefficient-complex maps in the first degree. -/
theorem leftExactFirstRetainedDegreeIso_naturality
    {K L : CochainComplex C ℤ} (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n] (f : K ⟶ L) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n ≫
        (leftExactFirstRetainedDegreeIso F L n).hom =
      (leftExactFirstRetainedDegreeIso F K n).hom ≫ F.map (homologyMap f n) :=
  HomologicalComplex.leftExactHomologyEdge_map_naturality (ComplexShape.up ℤ) F K n L f

/-- First-degree normalization is also natural between actual left-exact coefficient functors. -/
theorem leftExactFirstRetainedDegreeIso_functor_naturality
    (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] (τ : F ⟶ G)
    (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] :
    homologyMap ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app K) n ≫
        (leftExactFirstRetainedDegreeIso G K n).hom =
      (leftExactFirstRetainedDegreeIso F K n).hom ≫ τ.app (K.homology n) :=
  HomologicalComplex.leftExactHomologyEdge_naturality (ComplexShape.up ℤ) F K n G τ

/-- A quasi-isomorphism in the first degree between genuinely supported
complexes remains one in that degree under a left-exact functor. -/
theorem isIso_firstDegree_map_of_quasiIsoAt
    {K L : CochainComplex C ℤ} (n : ℤ) [K.IsStrictlyGE n] [L.IsStrictlyGE n]
    (f : K ⟶ L) [QuasiIsoAt f n] :
    IsIso (homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n) := by
  letI := isIso_leftExactHomologyEdge_firstDegree F K n
  letI := isIso_leftExactHomologyEdge_firstDegree F L n
  exact IsIso.of_isIso_fac_right
    (HomologicalComplex.leftExactHomologyEdge_map_naturality (ComplexShape.up ℤ) F K n L f)

/-- The actual first-degree cohomology map of the smart projection. -/
def retainedTruncationHomologyIso (K : CochainComplex C ℤ) (n : ℤ) :
    K.homology n ≅ (K.truncGE n).homology n :=
  HomologicalComplex.isoOfQuasiIsoAt (K.πTruncGE n) n

/-- The actual mapped truncation projection followed by its earned
first-degree comparison and the inverse retained-cohomology chart. -/
def leftExactVerticalTruncationMap (K : CochainComplex C ℤ) (n : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homology n ⟶ F.obj (K.homology n) :=
  homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map (K.πTruncGE n)) n ≫
    (leftExactFirstRetainedDegreeIso F (K.truncGE n) n).hom ≫
      F.map (retainedTruncationHomologyIso K n).inv

/-- This truncation construction is exactly the original forward homology map. -/
theorem leftExactVerticalTruncationMap_eq_homologyComparison (K : CochainComplex C ℤ) (n : ℤ) :
    leftExactVerticalTruncationMap F K n =
      HomologicalComplex.leftExactHomologyEdge (ComplexShape.up ℤ) F K n := by
  rw [leftExactVerticalTruncationMap, leftExactFirstRetainedDegreeIso_hom,
    HomologicalComplex.leftExactHomologyEdge_map_naturality]
  simp only [Category.assoc, ← F.map_comp, retainedTruncationHomologyIso,
    IsIso.hom_inv_id, F.map_id, Category.comp_id]

theorem leftExactVerticalTruncationMap_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n ≫
        leftExactVerticalTruncationMap F L n =
      leftExactVerticalTruncationMap F K n ≫ F.map (homologyMap f n) := by
  rw [leftExactVerticalTruncationMap_eq_homologyComparison,
    leftExactVerticalTruncationMap_eq_homologyComparison]
  exact HomologicalComplex.leftExactHomologyEdge_map_naturality (ComplexShape.up ℤ) F K n L f

end CochainComplex
