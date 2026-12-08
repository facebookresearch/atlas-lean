/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.ComplexAdjunction
public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.ZeroDifferentialProjective
public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.ScalarExtensionComplex
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Arbitrary-unbounded K-projective transport through exact right adjoints

For an additive adjunction F⊣G with G preserving homology, transpose an actual map F(K)→L
into K→G(L). Exactness of G makes the latter target acyclic. Genuine K-projectivity of K
provides a source null-homotopy; the existing adjunction cochain equivalence transposes its
degree−1 cochain back, and compatibility with the native Hom differential gives an actual
null-homotopy of the original map. Thus F(K) is K-projective without any support bound.

For arbitrary commutative scalar maps, native restriction is exact. Actual scalar extension
therefore transports arbitrary-unbounded source K-projectives. No scalar-flatness,
pointwise-projective-to-unbounded-K-projective assertion or output-model comparison is
assumed. Existence of a K-projective replacement for every arbitrary input remains separate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u₁ u₂ v₁ v₂ u

namespace CochainComplex

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Abelian C] [Abelian D] {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- Exact native coefficient functors preserve actual acyclic complexes in every integer degree. -/
theorem acyclic_map_of_preservesHomology [G.PreservesHomology]
    (L : CochainComplex D ℤ) (hL : L.Acyclic) :
    ((G.mapHomologicalComplex (.up ℤ)).obj L).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  let e := (HomologicalComplex.mapHomologyFunctorIso (c := .up ℤ) n G).app L
  exact (G.map_isZero ((hL n).isZero_homology)).of_iso e

/-- Transpose the actual source K-projective null-homotopy back through the additive adjunction.
The transposition and native differential are the existing general HomComplex APIs. -/
def kProjectiveAdjointNullHomotopy (adj : F ⊣ G) [G.PreservesHomology]
    (K : CochainComplex C ℤ) [K.IsKProjective] (L : CochainComplex D ℤ)
    (f : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ L) (hL : L.Acyclic) : Homotopy f 0 := by
  let ψ := complexHomAdjointEquiv adj f
  let h := IsKProjective.homotopyZero ψ (acyclic_map_of_preservesHomology L hL)
  simpa only [ψ, AddEquiv.symm_apply_apply] using
    CochainComplex.HomComplex.Homotopy.unadjointZero adj h

/-- Any additive left adjoint to an exact additive functor preserves genuine K-projectivity,
including arbitrary-unbounded source complexes. -/
theorem isKProjective_map_of_exact_rightAdjoint (adj : F ⊣ G) [G.PreservesHomology]
    (K : CochainComplex C ℤ) [K.IsKProjective] :
    ((F.mapHomologicalComplex (.up ℤ)).obj K).IsKProjective where
  nonempty_homotopy_zero f hL := ⟨kProjectiveAdjointNullHomotopy adj K _ f hL⟩

end CochainComplex

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Actual native scalar extension on all integer-indexed cochain complexes. -/
def scalarComplexExtension (f : R →+* S) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} S) ℤ :=
  BaseChange.extendComplexFunctor.{u, u, 0} f

/-- Arbitrary-unbounded K-projectives remain K-projective under actual scalar extension.
The proof uses the native adjunction and exact restriction, with no scalar-flatness input. -/
theorem scalarExtension_isKProjective (f : R →+* S)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) [K.IsKProjective] :
    ((scalarComplexExtension f).obj K).IsKProjective := by
  letI := BaseChange.extendModules_additive.{u, u, 0} f
  letI := BaseChange.restrictModules_preservesHomology.{u, u, 0} f
  exact CochainComplex.isKProjective_map_of_exact_rightAdjoint
    (ModuleCat.extendRestrictScalarsAdj f) K

/-- Actual scalar extension carries every QI between arbitrary-unbounded source K-projectives
by a genuine homotopy equivalence, not by an F-exactness assumption. -/
theorem scalarExtension_quasiIso_of_isKProjective (f : R →+* S)
    {K L : CochainComplex (ModuleCat.{u} R) ℤ} [K.IsKProjective] [L.IsKProjective]
    (ν : K ⟶ L) [QuasiIso ν] : QuasiIso ((scalarComplexExtension f).map ν) := by
  letI := BaseChange.extendModules_additive.{u, u, 0} f
  have hν := (CochainComplex.IsKProjective.quasiIso_iff ν).1 inferInstance
  exact HomologicalComplex.homotopyEquivalences_le_quasiIso _ _ _
    ((BaseChange.extendModules.{u, u, 0} f).homotopyEquivalences_mapHomologicalComplex_map ν hν)

end ModuleCat.DerivedTensor.UnboundedScalar
