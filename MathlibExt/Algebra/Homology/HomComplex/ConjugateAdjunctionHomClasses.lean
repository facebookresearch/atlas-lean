/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Adjunction.ConjugateHomNaturality
public import MathlibExt.Algebra.Homology.HomComplex.AdjunctionHomPairedNaturality

/-!
**Native conjugate transformations act naturally on the actual Hom-complex quotient.**

Let $F_1\dashv G_1$, $F_2\dashv G_2$ be additive adjunctions between
preadditive categories and let $\alpha:F_2\to F_1$ have native conjugate
$\beta:G_1\to G_2$. For integer complexes $K,L$, precomposition by
$\alpha_K:F_2(K)\to F_1(K)$ corresponds under the raw Hom adjunctions
to postcomposition by $\beta_L:G_1(L)\to G_2(L)$.

The pointwise Hom equation is earned from the native units and counits.
It holds on every integer Hom cochain, on the actual signed cocycle subgroup,
and on its native quotient by incoming differential images. Neither functor
nor transformation is assumed exact or invertible.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F₁ F₂ : C ⥤ D} {G₁ G₂ : D ⥤ C} [F₁.Additive] [F₂.Additive]
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)

/-- **Coefficientwise naturality under the actual native conjugate.**

For $\alpha:F_2\to F_1$ and a degree-$n$ cochain $z:F_1(K)\to L$,
the $F_2\dashv G_2$ adjoint of $z\circ\alpha_K$ equals the
$F_1\dashv G_1$ adjoint of $z$ postcomposed by its native conjugate $\beta_L$.
Both complex transformations are the original native mapped transformations.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_conjugate (α : F₂ ⟶ F₁) (n : ℤ)
    (z : Cochain ((F₁.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    adjunctionHomCochainAddEquiv adj₂ K L n
        ((Cochain.ofHom ((α.mapHomologicalComplex (.up ℤ)).app K)).comp z (zero_add n)) =
      (adjunctionHomCochainAddEquiv adj₁ K L n z).comp
        (Cochain.ofHom (((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L))
          (add_zero n) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  ext p q hpq : 1
  simp only [adjunctionHomCochainAddEquiv_v, Cochain.zero_cochain_comp_v,
    Cochain.comp_zero_cochain_v, Cochain.ofHom_v]
  change adj₂.homEquiv (K.X p) (L.X q) (α.app (K.X p) ≫ z.v p q hpq) =
    adj₁.homEquiv (K.X p) (L.X q) (z.v p q hpq) ≫
      (conjugateEquiv adj₁ adj₂ α).app (L.X q)
  exact Adjunction.homEquiv_conjugate adj₁ adj₂ α (z.v p q hpq)

/-- **Inverse coefficientwise naturality under the native conjugate.**

For a degree-$n$ cochain $z:K\to G_1(L)$, inverse $F_2\dashv G_2$
adjunction after $\beta_L$ equals inverse $F_1\dashv G_1$ adjunction
precomposed with $\alpha_K$. The transformations may be noninvertible.

Source: derived here.
-/
theorem adjunctionHomCochainAddEquiv_symm_conjugate (α : F₂ ⟶ F₁) (n : ℤ) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    ∀ z : Cochain K ((G₁.mapHomologicalComplex (.up ℤ)).obj L) n,
      (adjunctionHomCochainAddEquiv adj₂ K L n).symm
          (z.comp (Cochain.ofHom
            (((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L)) (add_zero n)) =
        (Cochain.ofHom ((α.mapHomologicalComplex (.up ℤ)).app K)).comp
          ((adjunctionHomCochainAddEquiv adj₁ K L n).symm z) (zero_add n) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  intro z
  apply (adjunctionHomCochainAddEquiv adj₂ K L n).injective
  rw [AddEquiv.apply_symm_apply, adjunctionHomCochainAddEquiv_conjugate,
    AddEquiv.apply_symm_apply]

/-- **Naturality on the actual signed Hom cocycle subgroup.**

For a native cocycle $z:F_1(K)\to L$ of integer degree $n$, its
adjoint under $F_2\dashv G_2$ after $\alpha_K$ equals its
$F_1\dashv G_1$ adjoint after the native conjugate $\beta_L$.
The underlying cochain equality preserves the original signed differential.

Source: derived here.
-/
theorem adjunctionHomCocycleAddEquiv_conjugate (α : F₂ ⟶ F₁) (n : ℤ)
    (z : Cocycle ((F₁.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    adjunctionHomCocycleAddEquiv adj₂ K L n
        (z.precomp ((α.mapHomologicalComplex (.up ℤ)).app K)) =
      (adjunctionHomCocycleAddEquiv adj₁ K L n z).postcomp
        (((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  apply Subtype.ext
  exact adjunctionHomCochainAddEquiv_conjugate adj₁ adj₂ K L α n z.1

/-- **Naturality on the original signed Hom cohomology quotient.**

For $e\in H^n\operatorname{Hom}(F_1(K),L)$, precomposition by
$\alpha_K$ under the second adjunction equals the first adjunction followed
by postcomposition with the actual native conjugate $\beta_L$.
The class maps are the existing quotient maps by incoming differential images.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_conjugate (α : F₂ ⟶ F₁) (n : ℤ)
    (e : CohomologyClass ((F₁.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    adjunctionHomClassAddEquiv adj₂ K L n
        (CohomologyClass.precompMap ((α.mapHomologicalComplex (.up ℤ)).app K) e) =
      CohomologyClass.postcompMap
        (((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L)
        (adjunctionHomClassAddEquiv adj₁ K L n e) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  obtain ⟨z, rfl⟩ := CohomologyClass.mk_surjective e
  rw [CohomologyClass.precompMap_mk, adjunctionHomClassAddEquiv_mk,
    adjunctionHomClassAddEquiv_mk, CohomologyClass.postcompMap_mk,
    adjunctionHomCocycleAddEquiv_conjugate]

/-- **Inverse naturality on the native Hom class quotient.**

For $e\in H^n\operatorname{Hom}(K,G_1(L))$, inverse second adjunction
after the native conjugate equals inverse first adjunction precomposed by
$\alpha_K$. No inverse transformation or desired class Iso is an input.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_symm_conjugate (α : F₂ ⟶ F₁) (n : ℤ) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    ∀ e : CohomologyClass K ((G₁.mapHomologicalComplex (.up ℤ)).obj L) n,
      (adjunctionHomClassAddEquiv adj₂ K L n).symm
          (CohomologyClass.postcompMap
            (((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L) e) =
        CohomologyClass.precompMap ((α.mapHomologicalComplex (.up ℤ)).app K)
          ((adjunctionHomClassAddEquiv adj₁ K L n).symm e) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  intro e
  apply (adjunctionHomClassAddEquiv adj₂ K L n).injective
  rw [AddEquiv.apply_symm_apply, adjunctionHomClassAddEquiv_conjugate,
    AddEquiv.apply_symm_apply]

end CochainComplex.HomComplex
