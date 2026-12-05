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
import Mathlib.Tactic.FinCases

/-!
# The homology extension between adjacent connecting maps

Let C be an abelian category, c a complex shape and S a short exact sequence of
c-complexes. For c.Rel k i and c.Rel i j, the connecting maps δ_k,i and δ_i,j
and the homology maps of S form a natural short exact sequence

coker(δ_k,i : H_k(S₃) → H_i(S₁)) → H_i(S₂) → ker(δ_i,j : H_i(S₃) → H_j(S₁)).

Its first arrow descends H_i(S.f) through the cokernel projection; its second
arrow lifts H_i(S.g) through the kernel inclusion. A morphism of short exact
sequences induces the corresponding cokernel, homology and kernel maps.
The construction is indexed by the two shape arrows and assumes no splitting,
projectivity or flatness.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}
  {S T U : ShortComplex (HomologicalComplex C c)}

/-- Let C be an abelian category, c a complex shape, S a short exact sequence of
c-complexes and c.Rel k i, c.Rel i j. The homology window is the four-arrow
complex H_k(S₃) → H_i(S₁) → H_i(S₂) → H_i(S₃) → H_j(S₁), with connecting
maps hS.δ k i and hS.δ i j and middle maps H_i(S.f), H_i(S.g). -/
def homologyWindow (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) : ComposableArrows C 4 :=
  ComposableArrows.mk₄ (hS.δ k i hki) (HomologicalComplex.homologyMap S.f i)
    (HomologicalComplex.homologyMap S.g i) (hS.δ i j hij)

/-- For a short exact sequence S of c-complexes in an abelian category C and
shape arrows k→i→j, hS.homologyWindow k i j is exact at its three inner
objects H_i(S₁), H_i(S₂) and H_i(S₃). -/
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

/-- Let S,T be short exact sequences of c-complexes in an abelian category C,
φ:S→T a morphism and k→i→j shape arrows. The induced homologyWindowMap has
components H_k(φ₃), H_i(φ₁), H_i(φ₂), H_i(φ₃), H_j(φ₁); these commute with
the connecting maps and the homology maps of S.f,S.g and T.f,T.g. -/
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

/-- For a short exact sequence S of c-complexes in an abelian category C and
shape arrows k→i→j, homologyWindowMap(id_S,hS,hS) is the identity on
hS.homologyWindow k i j. -/
@[simp]
theorem homologyWindowMap_id (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyWindowMap (𝟙 S) hS hS k i j hki hij = 𝟙 _ := by
  apply NatTrans.ext
  funext a
  fin_cases a <;> exact HomologicalComplex.homologyMap_id _ _

/-- For morphisms φ:S→T and ψ:T→U of short exact sequences of c-complexes in
an abelian category C and fixed shape arrows k→i→j, the window map of φ≫ψ
is homologyWindowMap(φ)≫homologyWindowMap(ψ). -/
theorem homologyWindowMap_comp (φ : S ⟶ T) (ψ : T ⟶ U)
    (hS : S.ShortExact) (hT : T.ShortExact) (hU : U.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyWindowMap (φ ≫ ψ) hS hU k i j hki hij =
      homologyWindowMap φ hS hT k i j hki hij ≫
        homologyWindowMap ψ hT hU k i j hki hij := by
  apply NatTrans.ext
  funext a
  fin_cases a <;> exact HomologicalComplex.homologyMap_comp _ _ _

/-- Let C be abelian, c a complex shape, S a short exact sequence of c-complexes
and k→i→j shape arrows. The homology extension is the short complex
coker(hS.δ k i) → H_i(S₂) → ker(hS.δ i j). Its first map descends H_i(S.f)
through the cokernel projection, and its second map lifts H_i(S.g) through
the kernel inclusion. -/
@[implicit_reducible]
def homologyExtensionSequence (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) : ShortComplex C :=
  (hS.homologyWindow k i j hki hij).middleKernelCokernelSequence
    (hS.homologyWindow_exact k i j hki hij).toIsComplex

@[simp]
theorem homologyExtensionSequence_X₁ (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).X₁ = cokernel (hS.δ k i hki) := rfl

@[simp]
theorem homologyExtensionSequence_X₂ (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).X₂ = S.X₂.homology i := rfl

@[simp]
theorem homologyExtensionSequence_X₃ (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).X₃ = kernel (hS.δ i j hij) := rfl

/-- For a short exact sequence S of c-complexes in abelian C and shape arrows
k→i→j, write E=hS.homologyExtensionSequence k i j and δ=hS.δ k i.
The cokernel projection satisfies cokernel.π δ ≫ E.f = H_i(S.f). -/
@[reassoc]
theorem homologyExtensionSequence_π_f (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    cokernel.π (hS.δ k i hki) ≫ (hS.homologyExtensionSequence k i j hki hij).f =
      HomologicalComplex.homologyMap S.f i :=
  (hS.homologyWindow k i j hki hij).middleKernelCokernelSequence_π_f
    (hS.homologyWindow_exact k i j hki hij).toIsComplex

/-- For a short exact sequence S of c-complexes in abelian C and shape arrows
k→i→j, write E=hS.homologyExtensionSequence k i j and δ=hS.δ i j.
The kernel inclusion satisfies E.g ≫ kernel.ι δ = H_i(S.g). -/
@[reassoc]
theorem homologyExtensionSequence_g_ι (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).g ≫ kernel.ι (hS.δ i j hij) =
      HomologicalComplex.homologyMap S.g i :=
  (hS.homologyWindow k i j hki hij).middleKernelCokernelSequence_g_ι
    (hS.homologyWindow_exact k i j hki hij).toIsComplex

/-- For a short exact sequence S of c-complexes in an abelian category C and
shape arrows k→i→j, hS.homologyExtensionSequence k i j is short exact:
0 → coker(hS.δ k i) → H_i(S₂) → ker(hS.δ i j) → 0. -/
theorem homologyExtensionSequence_shortExact (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    (hS.homologyExtensionSequence k i j hki hij).ShortExact :=
  (hS.homologyWindow k i j hki hij).middleKernelCokernelSequence_shortExact
    (hS.homologyWindow_exact k i j hki hij)

/-- For a morphism φ:S→T of short exact sequences of c-complexes in abelian C
and shape arrows k→i→j, homologyExtensionSequenceMap induces a morphism
between their homology extensions. Its components are the map of cokernels
of δ_k,i, H_i(φ₂), and the map of kernels of δ_i,j. -/
def homologyExtensionSequenceMap (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    hS.homologyExtensionSequence k i j hki hij ⟶
      hT.homologyExtensionSequence k i j hki hij :=
  ComposableArrows.middleKernelCokernelSequenceMap
    (homologyWindowMap φ hS hT k i j hki hij)
    (hS.homologyWindow_exact k i j hki hij).toIsComplex
    (hT.homologyWindow_exact k i j hki hij).toIsComplex

/-- For φ:S→T between short exact sequences of c-complexes in abelian C and
shape arrows k→i→j, the middle component of
homologyExtensionSequenceMap(φ,hS,hT,k,i,j) is H_i(φ₂). -/
@[simp]
theorem homologyExtensionSequenceMap_τ₂ (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact)
    (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    (homologyExtensionSequenceMap φ hS hT k i j hki hij).τ₂ =
      HomologicalComplex.homologyMap φ.τ₂ i := by
  rw [homologyExtensionSequenceMap,
    ComposableArrows.middleKernelCokernelSequenceMap_τ₂]
  rfl

/-- For φ:S→T between short exact sequences of c-complexes in abelian C and
shape arrows k→i→j, let Ψ=homologyExtensionSequenceMap(φ,hS,hT,k,i,j).
Its cokernel component satisfies cokernel.π(δ_S,k,i)≫Ψ.τ₁ =
H_i(φ₁)≫cokernel.π(δ_T,k,i), where δ_S and δ_T are the connecting maps. -/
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

/-- For φ:S→T between short exact sequences of c-complexes in abelian C and
shape arrows k→i→j, let Ψ=homologyExtensionSequenceMap(φ,hS,hT,k,i,j).
Its kernel component satisfies Ψ.τ₃≫kernel.ι(δ_T,i,j) =
kernel.ι(δ_S,i,j)≫H_i(φ₃), where δ_S and δ_T are the connecting maps. -/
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

/-- For a short exact sequence S of c-complexes in abelian C and shape arrows
k→i→j, homologyExtensionSequenceMap(id_S,hS,hS,k,i,j) is the identity
morphism of hS.homologyExtensionSequence k i j. -/
@[simp]
theorem homologyExtensionSequenceMap_id (hS : S.ShortExact) (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    homologyExtensionSequenceMap (𝟙 S) hS hS k i j hki hij = 𝟙 _ := by
  rw [homologyExtensionSequenceMap, homologyWindowMap_id]
  exact ComposableArrows.middleKernelCokernelSequenceMap_id
    (hS.homologyWindow_exact k i j hki hij).toIsComplex

/-- For φ:S→T and ψ:T→U between short exact sequences of c-complexes in
abelian C and fixed shape arrows k→i→j, the homology-extension map of φ≫ψ
is the composite homologyExtensionSequenceMap(φ)≫homologyExtensionSequenceMap(ψ). -/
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

end CategoryTheory.ShortComplex.ShortExact

namespace HomologicalComplex.HomologySequence

open CategoryTheory.ShortComplex.ShortExact

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι}

/-- Let C be abelian, c a complex shape and k→i→j fixed shape arrows.
The functor extensionShortComplexFunctor sends a short exact sequence S of
c-complexes to hS.homologyExtensionSequence k i j in ShortComplex C.
Its morphism map is homologyExtensionSequenceMap of the sequence morphism. -/
def extensionShortComplexFunctor (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j) :
    ShortComplex.ShortExactSequences (HomologicalComplex C c) ⥤ ShortComplex C where
  obj S := S.property.homologyExtensionSequence k i j hki hij
  map {S T} φ := homologyExtensionSequenceMap φ.hom S.property T.property k i j hki hij
  map_id S := homologyExtensionSequenceMap_id S.property k i j hki hij
  map_comp {S T U} φ ψ :=
    homologyExtensionSequenceMap_comp φ.hom ψ.hom
      S.property T.property U.property k i j hki hij

/-- Let C be abelian, c a complex shape and k→i→j fixed shape arrows.
The functor extensionFunctor sends short exact sequences of c-complexes to
short exact sequences in C, with value
0→coker(δ_k,i)→H_i(S₂)→ker(δ_i,j)→0 and morphism map homologyExtensionSequenceMap.
No splitting is assumed. -/
def extensionFunctor (k i j : ι) (hki : c.Rel k i) (hij : c.Rel i j) :
    ShortComplex.ShortExactSequences (HomologicalComplex C c) ⥤
      ShortComplex.ShortExactSequences C :=
  (ShortComplex.isShortExact C).lift (extensionShortComplexFunctor k i j hki hij)
    (fun S => S.property.homologyExtensionSequence_shortExact k i j hki hij)

@[simp]
theorem extensionFunctor_obj_obj (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j)
    (S : ShortComplex.ShortExactSequences (HomologicalComplex C c)) :
    ((extensionFunctor k i j hki hij).obj S).obj =
      S.property.homologyExtensionSequence k i j hki hij := rfl

@[simp]
theorem extensionFunctor_map_hom (k i j : ι)
    (hki : c.Rel k i) (hij : c.Rel i j)
    {S T : ShortComplex.ShortExactSequences (HomologicalComplex C c)} (φ : S ⟶ T) :
    ((extensionFunctor k i j hki hij).map φ).hom =
      homologyExtensionSequenceMap φ.hom S.property T.property k i j hki hij := rfl

end HomologicalComplex.HomologySequence
