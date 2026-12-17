/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientQuotient
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Ordered composition of finite-projective coefficient classes

Precomposition and postcomposition of actual coefficient transformations
preserve finite-projective vanishing. Native quotient lifting thus gives
their induced integer-linear class maps. Their identity and composition
laws retain the original categorical order.

A monomorphism postfactor at the actual generator gives an injective class
map, and an epimorphism prefactor gives the dual injectivity statement.
A genuine coefficient section earns surjectivity. No arbitrary generator
endomorphism is treated as a liftable natural coefficient transformation.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F G H K : ModuleCat.{vM} R ⥤ E}
  [F.Additive] [G.Additive] [H.Additive] [K.Additive]

/-- **Postcomposition induces an actual quotient class map.**
For \(\beta:G\Rightarrow H\), the map sends \([\alpha]\in Q(F,G)\)
to \([\alpha\gg\beta]\in Q(F,H)\).

**Context.** The functors are additive over an arbitrary small source
ring; actual zero of \(\alpha\) at the generator makes the composite zero.

Source: derived here. -/
def postcomp (β : G ⟶ H) : Class F G →ₗ[ℤ] Class F H :=
  (vanishingKernel F G).mapQ (vanishingKernel F H)
    (CategoryTheory.Linear.rightComp ℤ F β) (by
      intro α hα
      change α.app (ModuleCat.of R (Shrink.{vM} R)) = 0 at hα
      change α.app (ModuleCat.of R (Shrink.{vM} R)) ≫
        β.app (ModuleCat.of R (Shrink.{vM} R)) = 0
      rw [hα, zero_comp])

/-- **Postcomposition retains the original ordered representative.**
For \(\alpha:F\Rightarrow G\), one has
\(\operatorname{post}_\beta([\alpha])=[\alpha\gg\beta]\).

Source: derived here. -/
@[simp] theorem postcomp_classProjection (β : G ⟶ H) (α : F ⟶ G) :
    postcomp β (classProjection F G α) = classProjection F H (α ≫ β) := rfl

/-- **Precomposition induces the dual actual quotient map.**
For \(\alpha:F\Rightarrow G\), the map sends \([\beta]\in Q(G,H)\)
to \([\alpha\gg\beta]\in Q(F,H)\).

**Context.** Generator zero of the actual \(\beta\) makes the composite
zero. The preadditive target supplies native integer-linear composition.

Source: derived here. -/
def precomp (α : F ⟶ G) : Class G H →ₗ[ℤ] Class F H :=
  (vanishingKernel G H).mapQ (vanishingKernel F H)
    (CategoryTheory.Linear.leftComp ℤ H α) (by
      intro β hβ
      change β.app (ModuleCat.of R (Shrink.{vM} R)) = 0 at hβ
      change α.app (ModuleCat.of R (Shrink.{vM} R)) ≫
        β.app (ModuleCat.of R (Shrink.{vM} R)) = 0
      rw [hβ, comp_zero])

/-- **Precomposition retains the same original representative.**
For \(\beta:G\Rightarrow H\), the value is \([\alpha\gg\beta]\).

Source: derived here. -/
@[simp] theorem precomp_classProjection (α : F ⟶ G) (β : G ⟶ H) :
    precomp α (classProjection G H β) = classProjection F H (α ≫ β) := rfl

/-- **Identity postcomposition acts as the identity on quotient classes.**
For \(q\in Q(F,G)\), one has \(\operatorname{post}_{1_G}(q)=q\).

Source: derived here. -/
@[simp] theorem postcomp_id : postcomp (F := F) (𝟙 G) = LinearMap.id := by
  apply linearMap_ext
  intro α
  simp only [postcomp_classProjection, Category.comp_id, LinearMap.id_apply]

/-- **Identity precomposition acts as the identity on quotient classes.**
For \(q\in Q(F,G)\), one has \(\operatorname{pre}_{1_F}(q)=q\).

Source: derived here. -/
@[simp] theorem precomp_id : precomp (H := G) (𝟙 F) = LinearMap.id := by
  apply linearMap_ext
  intro β
  simp only [precomp_classProjection, Category.id_comp, LinearMap.id_apply]

/-- **Quotient postcomposition preserves the actual ordered composite.**
For \(\beta:G\Rightarrow H\), \(\gamma:H\Rightarrow K\), one has
\(\operatorname{post}_{\beta\gamma}=\operatorname{post}_\gamma\circ
\operatorname{post}_\beta\).

**Context.** The native class maps and the three actual coefficient
transformations have their original endpoints and categorical order.

Source: derived here. -/
theorem postcomp_comp (β : G ⟶ H) (γ : H ⟶ K) :
    postcomp (F := F) (β ≫ γ) = (postcomp γ).comp (postcomp β) := by
  apply linearMap_ext
  intro α
  simp only [LinearMap.comp_apply, postcomp_classProjection, Category.assoc]

/-- **Quotient precomposition preserves its contravariant order.**
For \(\alpha:F\Rightarrow G\), \(\beta:G\Rightarrow H\), one has
\(\operatorname{pre}_{\alpha\beta}=\operatorname{pre}_\alpha\circ
\operatorname{pre}_\beta\) on \(Q(H,K)\).

Source: derived here. -/
theorem precomp_comp (α : F ⟶ G) (β : G ⟶ H) :
    precomp (H := K) (α ≫ β) = (precomp α).comp (precomp β) := by
  apply linearMap_ext
  intro γ
  simp only [LinearMap.comp_apply, precomp_classProjection, Category.assoc]

/-- **Precomposition and postcomposition commute on the same actual class.**
For \(\alpha:F\Rightarrow G\), \(\gamma:H\Rightarrow K\), one has
\(\operatorname{post}_\gamma\operatorname{pre}_\alpha=
\operatorname{pre}_\alpha\operatorname{post}_\gamma\) on \(Q(G,H)\).

**Context.** Associativity earns this two-endpoint transport equation,
with no change of coefficient model or desired comparison premise.

Source: derived here. -/
theorem precomp_postcomp (α : F ⟶ G) (γ : H ⟶ K) :
    (postcomp γ).comp (precomp α) = (precomp α).comp (postcomp γ) := by
  apply linearMap_ext
  intro β
  simp only [LinearMap.comp_apply, precomp_classProjection, postcomp_classProjection,
    Category.assoc]

/-- **A generator-mono postfactor makes the quotient map injective.**
If \(\beta_{\operatorname{Shrink}R}\) is mono, then
\(\operatorname{post}_\beta:Q(F,G)\to Q(F,H)\) is injective.

**Context.** The proof cancels the actual generator postfactor and
detects equality of quotient classes, without assuming global faithfulness.

Source: derived here. -/
theorem postcomp_injective_of_generator_mono (β : G ⟶ H)
    [Mono (β.app (ModuleCat.of R (Shrink.{vM} R)))] : Function.Injective (postcomp (F := F) β) := by
  intro q q' h
  obtain ⟨α, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
  obtain ⟨α', rfl⟩ := (vanishingKernel F G).mkQ_surjective q'
  apply (classProjection_eq_iff_generator F G α α').mpr
  exact (cancel_mono (β.app (ModuleCat.of R (Shrink.{vM} R)))).mp
    ((classProjection_eq_iff_generator F H (α ≫ β) (α' ≫ β)).mp h)

/-- **A generator-epi prefactor makes the quotient precomposition map injective.**
If \(\alpha_{\operatorname{Shrink}R}\) is epi, then
\(\operatorname{pre}_\alpha:Q(G,H)\to Q(F,H)\) is injective.

**Context.** Cancellation is on the original generator component;
no exact coefficient functor or lift of an arbitrary generator map is assumed.

Source: derived here. -/
theorem precomp_injective_of_generator_epi (α : F ⟶ G)
    [Epi (α.app (ModuleCat.of R (Shrink.{vM} R)))] : Function.Injective (precomp (H := H) α) := by
  intro q q' h
  obtain ⟨β, rfl⟩ := (vanishingKernel G H).mkQ_surjective q
  obtain ⟨β', rfl⟩ := (vanishingKernel G H).mkQ_surjective q'
  apply (classProjection_eq_iff_generator G H β β').mpr
  exact (cancel_epi (α.app (ModuleCat.of R (Shrink.{vM} R)))).mp
    ((classProjection_eq_iff_generator F H (α ≫ β) (α ≫ β')).mp h)

/-- **An actual coefficient section earns quotient-postcomposition surjectivity.**
If \(s:H\Rightarrow G\) satisfies \(s\gg\beta=1_H\), then
\(\operatorname{post}_\beta:Q(F,G)\to Q(F,H)\) is surjective.

**Context.** The actual natural section gives the representative lift
\(\gamma\gg s\); generator epimorphism alone is not used as a lifting claim.

Source: derived here. -/
theorem postcomp_surjective_of_section (β : G ⟶ H) (s : H ⟶ G)
    (hs : s ≫ β = 𝟙 H) : Function.Surjective (postcomp (F := F) β) := by
  intro q
  obtain ⟨γ, rfl⟩ := (vanishingKernel F H).mkQ_surjective q
  refine ⟨classProjection F G (γ ≫ s), ?_⟩
  rw [postcomp_classProjection, Category.assoc, hs, Category.comp_id]

end MathlibExt.FiniteProjectiveCoefficientQuotient
