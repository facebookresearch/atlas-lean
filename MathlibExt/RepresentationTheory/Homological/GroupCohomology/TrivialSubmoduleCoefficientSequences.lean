/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

/-!
# Submodule coefficient sequences and trivial representations

For a submodule I of V, the inclusion and quotient projection form the short
exact sequence I → V → V/I. A module map carrying I into J induces a diagram
of these sequences. Giving every module the trivial group action preserves
short exactness and the induced restricted and quotient maps.
-/

@[expose] public noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace ModuleCat

variable {R : Type u} [CommRing R] (V : ModuleCat.{v} R) (I : Submodule R V)

/-- The inclusion and quotient projection of a submodule form a short complex. -/
def submoduleCoefficientSequence : ShortComplex (ModuleCat.{v} R) :=
  ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ
    (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero

/-- The submodule inclusion and quotient projection form a short exact sequence. -/
def submoduleCoefficientShortExact : (submoduleCoefficientSequence V I).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ I)
    I.subtype_injective I.mkQ_surjective

variable {V I} {W : ModuleCat.{v} R} {J : Submodule R W}

/-- Restrict a submodule-preserving module map to the two submodules. -/
def submoduleCoefficientRestrictedMap (f : V ⟶ W) (h : I ≤ J.comap f.hom) :
    ModuleCat.of R I ⟶ ModuleCat.of R J :=
  ModuleCat.ofHom ((f.hom.comp I.subtype).codRestrict J (fun x => h x.property))

/-- The quotient map induced by a submodule-preserving module map. -/
def submoduleCoefficientQuotientMap (f : V ⟶ W) (h : I ≤ J.comap f.hom) :
    ModuleCat.of R (V ⧸ I) ⟶ ModuleCat.of R (W ⧸ J) :=
  ModuleCat.ofHom (I.mapQ J f.hom h)

/-- A submodule-preserving module map induces a diagram of coefficient sequences. -/
def submoduleCoefficientDiagram (f : V ⟶ W) (h : I ≤ J.comap f.hom) :
    submoduleCoefficientSequence V I ⟶ submoduleCoefficientSequence W J where
  τ₁ := submoduleCoefficientRestrictedMap f h
  τ₂ := f
  τ₃ := submoduleCoefficientQuotientMap f h
  comm₁₂ := by ext x; rfl
  comm₂₃ := by ext x; rfl

@[simp]
lemma submoduleCoefficientRestrictedMap_apply (f : V ⟶ W) (h : I ≤ J.comap f.hom) (x : I) :
    ((submoduleCoefficientRestrictedMap f h).hom x).val = f.hom x.val := rfl

@[simp]
lemma submoduleCoefficientQuotientMap_mkQ (f : V ⟶ W) (h : I ≤ J.comap f.hom) (x : V) :
    (submoduleCoefficientQuotientMap f h).hom (I.mkQ x) = J.mkQ (f.hom x) := rfl

end ModuleCat

namespace Rep

variable {R : Type u} [CommRing R] {G : Type w} [Group G]
variable {S : ShortComplex (ModuleCat.{v} R)}

/-- Giving the coefficients trivial group actions preserves short exactness. -/
def trivialCoefficientShortExact (hS : S.ShortExact) :
    (S.map (Rep.trivialFunctor R G)).ShortExact where
  exact := by
    apply (forget₂ (Rep.{v} R G) (ModuleCat.{v} R)).reflects_exact_of_faithful
    change S.Exact
    exact hS.exact
  mono_f := (Rep.mono_iff_injective _).mpr ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
  epi_g := (Rep.epi_iff_surjective _).mpr ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)

/-- The submodule coefficient sequence with trivial group actions. -/
def trivialSubmoduleCoefficientSequence (V : ModuleCat.{v} R) (I : Submodule R V) :
    ShortComplex (Rep.{v} R G) :=
  (ModuleCat.submoduleCoefficientSequence V I).map (Rep.trivialFunctor R G)

/-- The submodule sequence is short exact as a sequence of trivial representations. -/
def trivialSubmoduleCoefficientShortExact (V : ModuleCat.{v} R) (I : Submodule R V) :
    (trivialSubmoduleCoefficientSequence (G := G) V I).ShortExact :=
  trivialCoefficientShortExact (ModuleCat.submoduleCoefficientShortExact V I)

/-- A submodule-preserving module map induces a diagram of trivial coefficient sequences. -/
def trivialSubmoduleCoefficientDiagram {V W : ModuleCat.{v} R}
    {I : Submodule R V} {J : Submodule R W} (f : V ⟶ W) (h : I ≤ J.comap f.hom) :
    trivialSubmoduleCoefficientSequence (G := G) V I ⟶ trivialSubmoduleCoefficientSequence W J :=
  (Rep.trivialFunctor R G).mapShortComplex.map (ModuleCat.submoduleCoefficientDiagram f h)

end Rep
