/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomPairedNaturality

/-!
**Composition of additive adjunctions on Hom cochains with arbitrary targets.**

Let $F_1\dashv G_1:C\rightleftarrows D$ and
$F_2\dashv G_2:D\rightleftarrows E$ be additive adjunctions. For integer
complexes $K$ in $C$ and $L$ in $E$, the composite Hom adjunction sends
cochains from $F_2(F_1(K))$ to $L$ to cochains from $K$ to $G_1(G_2(L))$.
It is the $F_2\dashv G_2$ Hom adjunction followed by the $F_1\dashv G_1$
Hom adjunction, using the native mapped-complex comparison on the source.

This identity holds on the actual cocycle subgroups and their native Hom
cohomology quotients, with the original signed differentials. Right-adjoint
additivity is derived at each stage. No exactness or support condition is imposed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F₁ : C ⥤ D} {G₁ : D ⥤ C} [F₁.Additive]
  {F₂ : D ⥤ E} {G₂ : E ⥤ D} [F₂.Additive]
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (K : CochainComplex C ℤ) (L : CochainComplex E ℤ)

/-- **Composition of the actual coefficientwise Hom cochain adjunctions.**

For a degree-$n$ cochain $z:(F_2\circ F_1)(K)\to L$, first use the
native source-complex comparison to view it on $F_2(F_1(K))$. Its composite
adjoint is obtained by the two coefficientwise Hom adjunctions in their native order.
The target is the original arbitrary complex $G_1(G_2(L))$.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_comp (n : ℤ)
    (z : Cochain (((F₁ ⋙ F₂).mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    let I := (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).app K
    adjunctionHomCochainAddEquiv (adj₁.comp adj₂) K L n z =
      adjunctionHomCochainAddEquiv adj₁ K ((G₂.mapHomologicalComplex (.up ℤ)).obj L) n
        (adjunctionHomCochainAddEquiv adj₂ ((F₁.mapHomologicalComplex (.up ℤ)).obj K) L n
          ((Cochain.ofHom I.hom).comp z (zero_add n))) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  dsimp only
  ext p q hpq
  simp only [adjunctionHomCochainAddEquiv_v, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]
  have hi : ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).app K).hom.f p =
      𝟙 (F₂.obj (F₁.obj (K.X p))) := rfl
  rw [hi, Category.id_comp, Adjunction.comp_homEquiv]
  rfl

/-- **Composition on the genuine Hom cocycle subgroup.**

For an arbitrary target complex $L$ and native degree-$n$ cocycle $z$,
the composite adjoint cocycle is the iterated adjoint after the native
mapped-complex source comparison. The underlying identity is the coefficientwise one.

Source: derived here.
-/
theorem adjunctionHomCocycleAddEquiv_comp (n : ℤ)
    (z : Cocycle (((F₁ ⋙ F₂).mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    let I := (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).app K
    adjunctionHomCocycleAddEquiv (adj₁.comp adj₂) K L n z =
      adjunctionHomCocycleAddEquiv adj₁ K ((G₂.mapHomologicalComplex (.up ℤ)).obj L) n
        (adjunctionHomCocycleAddEquiv adj₂ ((F₁.mapHomologicalComplex (.up ℤ)).obj K) L n
          (z.precomp I.hom)) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  dsimp only
  apply Subtype.ext
  exact adjunctionHomCochainAddEquiv_comp adj₁ adj₂ K L n z.1

/-- **Composition on the native quotient of genuine Hom cocycles.**

For a native degree-$n$ class $e:(F_2\circ F_1)(K)\to L$, the
composite class adjunction equals the two stage class adjunctions after the
original native source-complex comparison. Both classes are the existing
quotients by the actual signed outgoing differential images.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_comp (n : ℤ)
    (e : CohomologyClass (((F₁ ⋙ F₂).mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    let I := (Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).app K
    adjunctionHomClassAddEquiv (adj₁.comp adj₂) K L n e =
      adjunctionHomClassAddEquiv adj₁ K ((G₂.mapHomologicalComplex (.up ℤ)).obj L) n
        (adjunctionHomClassAddEquiv adj₂ ((F₁.mapHomologicalComplex (.up ℤ)).obj K) L n
          (CohomologyClass.precompMap I.hom e)) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  dsimp only
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective e
  rw [CohomologyClass.precompMap_mk, adjunctionHomClassAddEquiv_mk,
    adjunctionHomClassAddEquiv_mk, adjunctionHomClassAddEquiv_mk,
    adjunctionHomCocycleAddEquiv_comp]

end CochainComplex.HomComplex
