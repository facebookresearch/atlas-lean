/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.HomComplex.ConjugateAdjunctionHomClasses

/-!
**Ordered native conjugates compose on the actual Hom cohomology quotient.**

Let $F_i\dashv G_i$ be additive adjunctions, $\alpha:F_2\to F_1$ and
$\gamma:F_3\to F_2$. Native conjugation gives $\beta:G_1\to G_2$
and $\delta:G_2\to G_3$, with conjugate of $\alpha\circ\gamma$ equal
to $\delta\circ\beta$. This is the original native reverse-composition law.

On arbitrary integer Hom complexes, the corresponding class operation is
precomposition by the ordered left-adjoint transformations followed by the
third raw Hom adjunction, or the first raw adjunction followed by the two
ordered conjugate coefficient maps. Paired source- and target-complex maps
retain their original positions in this equation.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {F₁ F₂ F₃ : C ⥤ D} {G₁ G₂ G₃ : D ⥤ C}
  [F₁.Additive] [F₂.Additive] [F₃.Additive]
  (adj₁ : F₁ ⊣ G₁) (adj₂ : F₂ ⊣ G₂) (adj₃ : F₃ ⊣ G₃)
  (K : CochainComplex C ℤ) (L : CochainComplex D ℤ)

/-- **The native reverse-composition law acts on the actual class quotient.**

For $\alpha:F_2\to F_1$, $\gamma:F_3\to F_2$ and an integer
degree-$n$ class $e:F_1(K)\to L$, the third raw adjunction after
$\alpha_K\circ\gamma_K$ equals the first raw adjunction followed by
$\beta_L$ then $\delta_L$. The two right-adjoint maps have their native order.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_conjugate_comp
    (α : F₂ ⟶ F₁) (γ : F₃ ⟶ F₂) (n : ℤ)
    (e : CohomologyClass ((F₁.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    letI : G₃.Additive := adj₃.right_adjoint_additive
    adjunctionHomClassAddEquiv adj₃ K L n
        (CohomologyClass.precompMap (((γ ≫ α).mapHomologicalComplex (.up ℤ)).app K) e) =
      CohomologyClass.postcompMap
        (((conjugateEquiv adj₂ adj₃ γ).mapHomologicalComplex (.up ℤ)).app L)
        (CohomologyClass.postcompMap
          (((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L)
          (adjunctionHomClassAddEquiv adj₁ K L n e)) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  letI : G₃.Additive := adj₃.right_adjoint_additive
  rw [adjunctionHomClassAddEquiv_conjugate adj₁ adj₃ K L,
    ← conjugateEquiv_comp adj₁ adj₂ adj₃]
  have hm :
      (((conjugateEquiv adj₁ adj₂ α ≫ conjugateEquiv adj₂ adj₃ γ).mapHomologicalComplex
        (.up ℤ)).app L) =
      ((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L ≫
        ((conjugateEquiv adj₂ adj₃ γ).mapHomologicalComplex (.up ℤ)).app L := rfl
  rw [hm]
  exact (DFunLike.congr_fun (CohomologyClass.postcompMap_comp _ _)
    (adjunctionHomClassAddEquiv adj₁ K L n e)).symm

/-- **Inverse raw adjunction retains the same ordered native conjugates.**

For $e:K\to G_1(L)$ of integer degree $n$, applying $\beta_L$ and
$\delta_L$ before the inverse third adjunction equals inverse first
adjunction followed by the original combined left-adjoint source map.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_symm_conjugate_comp
    (α : F₂ ⟶ F₁) (γ : F₃ ⟶ F₂) (n : ℤ) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    letI : G₃.Additive := adj₃.right_adjoint_additive
    ∀ e : CohomologyClass K ((G₁.mapHomologicalComplex (.up ℤ)).obj L) n,
      (adjunctionHomClassAddEquiv adj₃ K L n).symm
          (CohomologyClass.postcompMap
            (((conjugateEquiv adj₂ adj₃ γ).mapHomologicalComplex (.up ℤ)).app L)
            (CohomologyClass.postcompMap
              (((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L) e)) =
        CohomologyClass.precompMap (((γ ≫ α).mapHomologicalComplex (.up ℤ)).app K)
          ((adjunctionHomClassAddEquiv adj₁ K L n).symm e) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  letI : G₃.Additive := adj₃.right_adjoint_additive
  intro e
  apply (adjunctionHomClassAddEquiv adj₃ K L n).injective
  rw [AddEquiv.apply_symm_apply, adjunctionHomClassAddEquiv_conjugate_comp adj₁ adj₂ adj₃,
    AddEquiv.apply_symm_apply]

/-- **Paired source and target complex maps commute with native conjugate transport.**

For $\phi:K'\to K$, $\psi:L\to L'$ and $\alpha:F_2\to F_1$,
first precompose by $\alpha_K$ and then apply the original paired complex
maps under $F_2$. Its raw adjoint is the first raw adjoint postcomposed by
$\beta_L$, then acted on by $\phi$ and $G_2(\psi)$.

Source: derived here.
-/
theorem adjunctionHomClassAddEquiv_conjugate_paired
    {K' : CochainComplex C ℤ} {L' : CochainComplex D ℤ}
    (φ : K' ⟶ K) (ψ : L ⟶ L') (α : F₂ ⟶ F₁) (n : ℤ)
    (e : CohomologyClass ((F₁.mapHomologicalComplex (.up ℤ)).obj K) L n) :
    letI : G₁.Additive := adj₁.right_adjoint_additive
    letI : G₂.Additive := adj₂.right_adjoint_additive
    adjunctionHomClassAddEquiv adj₂ K' L' n
        (CohomologyClass.postcompMap ψ
          (CohomologyClass.precompMap ((F₂.mapHomologicalComplex (.up ℤ)).map φ)
            (CohomologyClass.precompMap ((α.mapHomologicalComplex (.up ℤ)).app K) e))) =
      CohomologyClass.postcompMap ((G₂.mapHomologicalComplex (.up ℤ)).map ψ)
        (CohomologyClass.precompMap φ
          (CohomologyClass.postcompMap
            (((conjugateEquiv adj₁ adj₂ α).mapHomologicalComplex (.up ℤ)).app L)
            (adjunctionHomClassAddEquiv adj₁ K L n e))) := by
  letI : G₁.Additive := adj₁.right_adjoint_additive
  letI : G₂.Additive := adj₂.right_adjoint_additive
  rw [adjunctionHomClassAddEquiv_paired, adjunctionHomClassAddEquiv_conjugate adj₁ adj₂ K L]

end CochainComplex.HomComplex
