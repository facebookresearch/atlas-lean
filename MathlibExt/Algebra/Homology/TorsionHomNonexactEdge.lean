/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IntegralTwoTermHomology
public import MathlibExt.Algebra.Homology.MapHomologyLeftExactCokernel
public import MathlibExt.Algebra.Homology.MapHomologyLeftExactFunctor

/-!
# A genuinely nonexact left-exact forward homology edge

Native Homℤ(ZMod 2,−) sends both integer terms of the original complex
ℤ --×2→ ℤ to zero, so the mapped complex has zero first homology.
The native original first homology is ZMod 2, and applying the same
Hom functor gives the actual nonzero identity endomorphism. The
genuine forward edge is therefore zero and neither epimorphic nor
invertible. Its selected boundary cokernel is not preserved.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.TorsionHomNonexactEdge

open ModuleCat.TorsionHomLeftExact IntegralTwoTerm
local notation "MC" => ModuleCat.{0} ℤ
local notation "c" => ComplexShape.up ℕ
local notation "F" => ModuleCat.TorsionHomLeftExact.functor
local notation "K" => IntegralTwoTerm.complex

/-- The actual termwise image of the original two-term complex. -/
def mappedComplex : CochainComplex MC ℕ := (F.mapHomologicalComplex c).obj K

/-- The actual mapped degree-one term is zero. -/
theorem mapped_term_one_isZero : IsZero (mappedComplex.X 1) := by
  change IsZero (F.obj K.X 1)
  rw [complex_X_one]
  exact integers_value_isZero

/-- The native first homology of the actual mapped complex is zero. -/
theorem mapped_homology_one_isZero : IsZero (mappedComplex.homology 1) := by
  have h : (mappedComplex.sc 1).Exact :=
    (mappedComplex.sc 1).exact_of_isZero_X₂ mapped_term_one_isZero
  exact (mappedComplex.sc 1).exact_iff_isZero_homology.mp h

/-- The actual target value of the original Hom functor is ZMod 2. -/
def targetIso : F.obj (K.homology 1) ≅ torsion := F.mapIso homologyOneIso ≪≫ torsion_value_iso

/-- The original identity element transported into the actual edge target. -/
def targetIdentity : F.obj (K.homology 1) := (F.mapIso homologyOneIso).inv identityElement

theorem targetIdentity_coordinate : targetIso.hom targetIdentity = (1 : ZMod 2) := by
  change evaluateOne ((F.mapIso homologyOneIso).hom ((F.mapIso homologyOneIso).inv identityElement)) = _
  have h := congrArg (fun f : F.obj torsion ⟶ F.obj torsion => f identityElement)
    (F.mapIso homologyOneIso).inv_hom_id
  rw [h]
  rfl

theorem targetIdentity_ne_zero : targetIdentity ≠ 0 := by
  intro h
  have v := congrArg (fun x : F.obj (K.homology 1) => targetIso.hom x) h
  rw [targetIdentity_coordinate, map_zero] at v
  norm_num at v

/-- The actual original forward homology edge, with no exactness input. -/
def edge : mappedComplex.homology 1 ⟶ F.obj (K.homology 1) := leftExactHomologyEdge c F K 1

theorem edge_zero : edge = 0 := mapped_homology_one_isZero.eq_of_src _ _

/-- The actual source-zero and target-identity values prove non-epimorphy of the genuine edge. -/
theorem edge_not_epi : ¬ Epi edge := by
  intro h
  letI := h
  have hs := (ModuleCat.epi_iff_surjective edge).mp inferInstance
  obtain ⟨x, hx⟩ := hs targetIdentity
  letI : Subsingleton (mappedComplex.homology 1) := ModuleCat.subsingleton_of_isZero mapped_homology_one_isZero
  have hx0 : x = 0 := Subsingleton.elim _ _
  apply targetIdentity_ne_zero
  rw [← hx, hx0, map_zero]

theorem edge_not_isIso : ¬ IsIso edge := by
  intro h
  letI := h
  exact edge_not_epi inferInstance

/-- This actual left-exact functor fails the precise incoming boundary-cokernel criterion. -/
theorem boundary_cokernel_not_preserved : ¬ PreservesColimit (parallelPair (K.sc 1).toCycles 0) F := by
  intro h
  letI := h
  have hi := leftExactHomologyEdge_isIso_of_preservesBoundaryCokernel c F K 1
  exact edge_not_isIso hi

end HomologicalComplex.TorsionHomNonexactEdge
