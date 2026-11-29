/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactSequence
public import MathlibExt.Algebra.Homology.ShortComplex.ShortExactSequences
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Tactic.FinCases

/-!
# The homology extension between adjacent connecting maps

Let S be a short exact sequence of complexes of shape c in an abelian category C,
and let k → i → j be actual arrows of c. The three consecutive exact homology rows
give a natural short exact sequence

coker(δ : H_k(S₃) → H_i(S₁)) → H_i(S₂) → ker(δ : H_i(S₃) → H_j(S₁)).

Its arrows are the descent of H_i(S.f) and the lift of H_i(S.g). Morphisms of short
exact sequences induce the canonical cokernel, homology and kernel maps. No splitting,
projectivity or flatness is required. Both adjacent arrows are part of the construction;
a missing endpoint arrow is not silently replaced by a boundary.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T U : ShortComplex (HomologicalComplex C c)}

/-- For a short exact sequence S of c-complexes in an abelian category and arrows k→i→j,
the four-arrow homology window is H_k(S₃)→H_i(S₁)→H_i(S₂)→H_i(S₃)→H_j(S₁).
Its outer arrows are the native connecting maps and its inner arrows are induced by S. -/
def homologyWindow (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) : ComposableArrows C 4 :=
  ComposableArrows.mk₄ (hS.δ k i hki) (HomologicalComplex.homologyMap S.f i)
    (HomologicalComplex.homologyMap S.g i) (hS.δ i j hij)

/-- The homology window of a short exact sequence in an abelian category is exact at
H_i(S₁), H_i(S₂) and H_i(S₃), for any actual shape arrows k→i→j. -/
theorem homologyWindow_exact (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyWindow k i j hki hij).Exact := by
  change (ComposableArrows.mk₄ (hS.δ k i hki) (HomologicalComplex.homologyMap S.f i)
    (HomologicalComplex.homologyMap S.g i) (hS.δ i j hij)).Exact
  exact ComposableArrows.exact_of_δ₀
    (hS.homology_exact₁ k i hki).exact_toComposableArrows
    (ComposableArrows.exact_of_δ₀
      (hS.homology_exact₂ i).exact_toComposableArrows
      (hS.homology_exact₃ i j hij).exact_toComposableArrows)

/-- A morphism φ:S→T of short exact sequences of c-complexes induces the map of four-arrow
windows whose components are H_k(φ₃), H_i(φ₁), H_i(φ₂), H_i(φ₃) and H_j(φ₁).
The connecting squares are native boundary naturality; k→i→j are actual shape arrows. -/
def homologyWindowMap (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    hS.homologyWindow k i j hki hij ⟶ hT.homologyWindow k i j hki hij :=
  ComposableArrows.homMk₄
    (HomologicalComplex.homologyMap φ.τ₃ k)
    (HomologicalComplex.homologyMap φ.τ₁ i)
    (HomologicalComplex.homologyMap φ.τ₂ i)
    (HomologicalComplex.homologyMap φ.τ₃ i)
    (HomologicalComplex.homologyMap φ.τ₁ j)
    (HomologicalComplex.HomologySequence.δ_naturality φ hS hT k i hki)
    (ComposableArrows.naturality'
      (HomologicalComplex.HomologySequence.mapComposableArrows₂ φ i)
      0 1 (Nat.le_succ 0) (Nat.le_succ 1))
    (ComposableArrows.naturality'
      (HomologicalComplex.HomologySequence.mapComposableArrows₂ φ i)
      1 2 (Nat.le_succ 1) (Nat.le_refl 2))
    (HomologicalComplex.HomologySequence.δ_naturality φ hS hT i j hij)

/-- The identity on a short exact sequence induces the identity on its homology window,
in any abelian category and for any shape arrows k→i→j. -/
@[simp]
theorem homologyWindowMap_id (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyWindowMap (𝟙 S) hS hS k i j hki hij = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  fin_cases a <;> exact HomologicalComplex.homologyMap_id _ _

/-- Window maps preserve composition of morphisms of short exact sequences in an abelian
category, using the same shape arrows k→i→j at source, intermediate and target. -/
theorem homologyWindowMap_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyWindowMap (φ ≫ ψ) hS hU k i j hki hij =
      homologyWindowMap φ hS hT k i j hki hij ≫
        homologyWindowMap ψ hT hU k i j hki hij := by
  apply NatTrans.ext
  funext a
  fin_cases a <;> exact HomologicalComplex.homologyMap_comp _ _ _

/-- For a short exact sequence S of c-complexes in an abelian category and arrows k→i→j,
descend H_i(S.f) through the cokernel of δ_k,i and lift H_i(S.g) to the kernel of δ_i,j.
These canonical maps form coker(δ_k,i)→H_i(S₂)→ker(δ_i,j). -/
@[implicit_reducible]
def homologyExtensionSequence (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) : ShortComplex C :=
  (hS.homologyWindow k i j hki hij).middleKernelCokernelSequence
    (hS.homologyWindow_exact k i j hki hij).toIsComplex

/-- The left term of the homology extension of S is the cokernel of the actual boundary
H_k(S₃)→H_i(S₁), in the same abelian category and degrees k→i→j. -/
@[simp]
theorem homologyExtensionSequence_X₁ (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).X₁ = cokernel (hS.δ k i hki) := rfl

/-- The middle term of the homology extension is the original degree-i homology of S₂,
without reindexing, for any abelian category and actual arrows k→i→j. -/
@[simp]
theorem homologyExtensionSequence_X₂ (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).X₂ = S.X₂.homology i := rfl

/-- The right term of the homology extension is the kernel of the actual boundary
H_i(S₃)→H_j(S₁), in the same abelian category and degrees k→i→j. -/
@[simp]
theorem homologyExtensionSequence_X₃ (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).X₃ = kernel (hS.δ i j hij) := rfl

/-- In the homology extension of a short exact sequence S, the cokernel quotient followed
by the first arrow is H_i(S.f), for the actual adjacent boundaries k→i→j. -/
@[reassoc]
theorem homologyExtensionSequence_π_f (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    cokernel.π (hS.δ k i hki) ≫ (hS.homologyExtensionSequence k i j hki hij).f =
      HomologicalComplex.homologyMap S.f i :=
  (hS.homologyWindow k i j hki hij).middleKernelCokernelSequence_π_f
    (hS.homologyWindow_exact k i j hki hij).toIsComplex

/-- In the homology extension of S, the second arrow followed by the kernel inclusion is
H_i(S.g), for any short exact sequence in an abelian category and shape arrows k→i→j. -/
@[reassoc]
theorem homologyExtensionSequence_g_ι (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).g ≫ kernel.ι (hS.δ i j hij) =
      HomologicalComplex.homologyMap S.g i :=
  (hS.homologyWindow k i j hki hij).middleKernelCokernelSequence_g_ι
    (hS.homologyWindow_exact k i j hki hij).toIsComplex

/-- The canonical homology extension coker(δ_k,i)→H_i(S₂)→ker(δ_i,j) is short exact
for every short exact sequence S in an abelian category and actual arrows k→i→j. -/
theorem homologyExtensionSequence_shortExact (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).ShortExact :=
  (hS.homologyWindow k i j hki hij).middleKernelCokernelSequence_shortExact
    (hS.homologyWindow_exact k i j hki hij)

/-- A morphism φ:S→T of short exact sequences induces the canonical map of homology
extensions: its components are the induced cokernel map, H_i(φ₂), and induced kernel map.
Both extensions use the same actual shape arrows k→i→j in the abelian target category. -/
def homologyExtensionSequenceMap (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    hS.homologyExtensionSequence k i j hki hij ⟶
      hT.homologyExtensionSequence k i j hki hij :=
  ComposableArrows.middleKernelCokernelSequenceMap
    (homologyWindowMap φ hS hT k i j hki hij)
    (hS.homologyWindow_exact k i j hki hij).toIsComplex
    (hT.homologyWindow_exact k i j hki hij).toIsComplex

/-- The middle component of the induced map of homology extensions is H_i(φ₂), for any
morphism φ:S→T of short exact sequences and actual shape arrows k→i→j. -/
@[simp]
theorem homologyExtensionSequenceMap_τ₂ (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionSequenceMap φ hS hT k i j hki hij).τ₂ =
      HomologicalComplex.homologyMap φ.τ₂ i := by
  rw [homologyExtensionSequenceMap,
    ComposableArrows.middleKernelCokernelSequenceMap_τ₂]
  rfl

/-- The cokernel component of the induced map of homology extensions commutes with the
quotients of H_i(S₁) and H_i(T₁): π_S≫φ_left=H_i(φ₁)≫π_T. The boundaries are δ_k,i. -/
@[reassoc]
theorem homologyExtensionSequenceMap_π (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    cokernel.π (hS.δ k i hki) ≫
      (homologyExtensionSequenceMap φ hS hT k i j hki hij).τ₁ =
        HomologicalComplex.homologyMap φ.τ₁ i ≫ cokernel.π (hT.δ k i hki) :=
  ComposableArrows.middleKernelCokernelSequenceMap_π
    (homologyWindowMap φ hS hT k i j hki hij)
    (hS.homologyWindow_exact k i j hki hij).toIsComplex
    (hT.homologyWindow_exact k i j hki hij).toIsComplex

/-- The kernel component of the induced map of homology extensions commutes with the
inclusions into H_i(S₃) and H_i(T₃): φ_right≫ι_T=ι_S≫H_i(φ₃). The boundaries are δ_i,j. -/
@[reassoc]
theorem homologyExtensionSequenceMap_ι (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionSequenceMap φ hS hT k i j hki hij).τ₃ ≫ kernel.ι (hT.δ i j hij) =
      kernel.ι (hS.δ i j hij) ≫ HomologicalComplex.homologyMap φ.τ₃ i :=
  ComposableArrows.middleKernelCokernelSequenceMap_ι
    (homologyWindowMap φ hS hT k i j hki hij)
    (hS.homologyWindow_exact k i j hki hij).toIsComplex
    (hT.homologyWindow_exact k i j hki hij).toIsComplex

/-- The identity of a short exact sequence induces the identity of its canonical homology
extension, in any abelian category and for any fixed actual shape arrows k→i→j. -/
@[simp]
theorem homologyExtensionSequenceMap_id (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyExtensionSequenceMap (𝟙 S) hS hS k i j hki hij = 𝟙 _ := by
  rw [homologyExtensionSequenceMap, homologyWindowMap_id]
  exact ComposableArrows.middleKernelCokernelSequenceMap_id
    (hS.homologyWindow_exact k i j hki hij).toIsComplex

/-- Maps of homology extensions preserve composition of maps of short exact sequences,
with the original shape arrows k→i→j at each stage. -/
theorem homologyExtensionSequenceMap_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyExtensionSequenceMap (φ ≫ ψ) hS hU k i j hki hij =
      homologyExtensionSequenceMap φ hS hT k i j hki hij ≫
        homologyExtensionSequenceMap ψ hT hU k i j hki hij := by
  rw [homologyExtensionSequenceMap, homologyWindowMap_comp]
  exact ComposableArrows.middleKernelCokernelSequenceMap_comp
    (homologyWindowMap φ hS hT k i j hki hij)
    (homologyWindowMap ψ hT hU k i j hki hij)
    (hS.homologyWindow_exact k i j hki hij).toIsComplex
    (hT.homologyWindow_exact k i j hki hij).toIsComplex
    (hU.homologyWindow_exact k i j hki hij).toIsComplex

/-- Fix actual shape arrows k→i→j. A short exact sequence of c-complexes in an abelian
category is sent functorially to its canonical homology extension, regarded as a short
complex. The object and morphism maps are those constructed above. -/
def homologyExtensionShortComplexFunctor (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    ShortComplex.ShortExactSequences (HomologicalComplex C c) ⥤ ShortComplex C where
  obj S := S.property.homologyExtensionSequence k i j hki hij
  map {S T} φ := homologyExtensionSequenceMap φ.hom S.property T.property k i j hki hij
  map_id S := homologyExtensionSequenceMap_id S.property k i j hki hij
  map_comp {S T U} φ ψ :=
    homologyExtensionSequenceMap_comp φ.hom ψ.hom
      S.property T.property U.property k i j hki hij

/-- Fix actual arrows k→i→j in an arbitrary complex shape and an abelian category C.
The homology extension is a functor from short exact sequences of c-complexes to short
exact sequences in C. Short exactness of every output is earned from the native homology
rows and the canonical clip; no splitting or target exactness certificate is an input. -/
def homologyExtensionFunctor (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    ShortComplex.ShortExactSequences (HomologicalComplex C c) ⥤
      ShortComplex.ShortExactSequences C :=
  (ShortComplex.isShortExact C).lift (homologyExtensionShortComplexFunctor k i j hki hij)
    (fun S => S.property.homologyExtensionSequence_shortExact k i j hki hij)

/-- The underlying short complex of the extension functor at S is the literal cokernel–
homology–kernel sequence, for the fixed shape arrows k→i→j. -/
@[simp]
theorem homologyExtensionFunctor_obj_obj (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j)
    (S : ShortComplex.ShortExactSequences (HomologicalComplex C c)) :
    ((homologyExtensionFunctor k i j hki hij).obj S).obj =
      S.property.homologyExtensionSequence k i j hki hij := rfl

/-- The underlying map of the extension functor is the induced cokernel–homology–kernel
map of the original short exact sequences, at the same shape arrows k→i→j. -/
@[simp]
theorem homologyExtensionFunctor_map_hom (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j)
    {S T : ShortComplex.ShortExactSequences (HomologicalComplex C c)} (φ : S ⟶ T) :
    ((homologyExtensionFunctor k i j hki hij).map φ).hom =
      homologyExtensionSequenceMap φ.hom S.property T.property k i j hki hij := rfl

end CategoryTheory.ShortComplex.ShortExact
