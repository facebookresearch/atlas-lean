/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientQuotientComposition
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Exact kernel, image, and cokernel of quotient coefficient operators

Postcomposition by an actual coefficient endomorphism acts on the native
finite-projective quotient. Its kernel is detected by the actual generator
Hom operator. Its image requires a single global coefficient lift whose
composite agrees on every finite projective module. The cokernel chart is
the native third isomorphism theorem for the sum of the vanishing kernel
and the actual global postcomposition range.

These constructions retain the original maps and all independent universes.
No pointwise lift is promoted to a natural transformation and no desired
cokernel isomorphism is supplied as a premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (F G : ModuleCat.{vM} R ⥤ E) [F.Additive] [G.Additive]

/-- **Evaluation of the actual coefficient class is well-defined.**
The linear map \(\bar e_R:Q(F,G)\to\operatorname{Hom}(F_R,G_R)\)
sends \([\alpha]\) to \(\alpha_R\).

**Context.** The quotient is by the actual evaluation kernel, and
native quotient lifting supplies this map into the original generator hom group.

Source: derived here. -/
def classEvaluation : Class F G →ₗ[ℤ]
    (F.obj (ModuleCat.of R (Shrink.{vM} R)) ⟶
      G.obj (ModuleCat.of R (Shrink.{vM} R))) :=
  (vanishingKernel F G).liftQ (generatorEvaluation F G) le_rfl

/-- **Class evaluation retains its original representative component.**
For \(\alpha:F\Rightarrow G\), one has \(\bar e_R([\alpha])=\alpha_R\).

Source: derived here. -/
@[simp] theorem classEvaluation_classProjection (α : F ⟶ G) :
    classEvaluation F G (classProjection F G α) =
      α.app (ModuleCat.of R (Shrink.{vM} R)) := rfl

/-- **Actual quotient evaluation is faithful.**
The map \(\bar e_R:Q(F,G)\to\operatorname{Hom}(F_R,G_R)\) is injective.

**Context.** This is injectivity after quotienting by the proved
vanishing kernel, not injectivity of evaluation on all natural transformations.

Source: derived here. -/
theorem classEvaluation_injective : Function.Injective (classEvaluation F G) := by
  intro q q' h
  obtain ⟨α, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
  obtain ⟨β, rfl⟩ := (vanishingKernel F G).mkQ_surjective q'
  exact (classProjection_eq_iff_generator F G α β).mpr h

/-- **Quotient postcomposition retains the actual generator Hom operator.**
For \(\beta:G\Rightarrow G\), one has
\(\bar e_R(\operatorname{post}_\beta(q))=\bar e_R(q)\gg\beta_R\).

**Context.** The statement holds on every class by the native quotient
projection, retaining the original coefficient endomorphism and generator.

Source: derived here. -/
theorem classEvaluation_postcomp (β : G ⟶ G) (q : Class F G) :
    classEvaluation F G (postcomp β q) = classEvaluation F G q ≫
      β.app (ModuleCat.of R (Shrink.{vM} R)) := by
  obtain ⟨α, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
  rfl

/-- **The quotient operator kernel is the faithful generator kernel pullback.**
The kernel of \(\operatorname{post}_\beta\) equals the pullback along
\(\bar e_R\) of the kernel of right composition by \(\beta_R\).

**Context.** Both kernels are native linear kernels. Faithfulness of
the actual quotient evaluation, rather than an expected comparison, proves equality.

Source: derived here. -/
theorem ker_postcomp_eq_generator_comap (β : G ⟶ G) :
    (postcomp (F := F) β).ker =
      (CategoryTheory.Linear.rightComp ℤ
        (F.obj (ModuleCat.of R (Shrink.{vM} R)))
        (β.app (ModuleCat.of R (Shrink.{vM} R)))).ker.comap (classEvaluation F G) := by
  apply Submodule.ext
  intro q
  change postcomp β q = 0 ↔ classEvaluation F G q ≫
    β.app (ModuleCat.of R (Shrink.{vM} R)) = 0
  constructor
  · intro h
    rw [← classEvaluation_postcomp, h, map_zero]
  · intro h
    apply classEvaluation_injective F G
    rw [classEvaluation_postcomp, h, map_zero]

/-- **A zero operator class is actual finite-projective composite vanishing.**
For \(\alpha:F\Rightarrow G\), the condition
\(\operatorname{post}_\beta([\alpha])=0\) means
\(\alpha_M\gg\beta_M=0\) on every finite projective \(M\).

**Context.** The actual global coefficient maps and their ordered
composition are retained; no objectwise choice of another lift is involved.

Source: derived here. -/
theorem postcomp_classProjection_zero_iff (β : G ⟶ G) (α : F ⟶ G) :
    postcomp β (classProjection F G α) = 0 ↔ ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → α.app M ≫ β.app M = 0 := by
  exact classProjection_eq_zero_iff F G (α ≫ β)

/-- **The operator image requires one actual global coefficient lift.**
The class \([\alpha]\) belongs to \(\operatorname{range}(\operatorname{post}_\beta)\)
exactly when some \(\gamma:F\Rightarrow G\) satisfies
\(\gamma_M\gg\beta_M=\alpha_M\) for every finite projective \(M\).

**Context.** The same global \(\gamma\) works for the entire class of
modules. Separate unrelated pointwise lifts are not used.

Source: derived here. -/
theorem classProjection_mem_range_postcomp_iff (β : G ⟶ G) (α : F ⟶ G) :
    classProjection F G α ∈ (postcomp (F := F) β).range ↔
      ∃ γ : F ⟶ G, ∀ M : ModuleCat.{vM} R,
        Module.Finite R M → Module.Projective R M → γ.app M ≫ β.app M = α.app M := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨γ, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
    exact ⟨γ, (classProjection_eq_iff F G (γ ≫ β) α).mp hq⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨classProjection F G γ, (classProjection_eq_iff F G (γ ≫ β) α).mpr hγ⟩

/-- **The quotient operator range is the projection of its actual global range.**
The equality is
\(\operatorname{range}(\operatorname{post}_\beta)=
\operatorname{range}(-\gg\beta)\cdot\operatorname{mkQ}\).

**Context.** The right-hand side is the native submodule image under
the quotient projection, with the original global natural transformations.

Source: derived here. -/
theorem range_postcomp_eq_projected_range (β : G ⟶ G) :
    (postcomp (F := F) β).range =
      (CategoryTheory.Linear.rightComp ℤ F β).range.map (classProjection F G) := by
  change ((vanishingKernel F G).mapQ (vanishingKernel F G)
    (CategoryTheory.Linear.rightComp ℤ F β) _).range =
      (CategoryTheory.Linear.rightComp ℤ F β).range.map (vanishingKernel F G).mkQ
  exact Submodule.range_mapQ _ _ _ _

/-- **The coefficient-operator cokernel has the native sum-quotient chart.**
The equivalence is
\(Q(F,G)/\operatorname{range}(\operatorname{post}_\beta)
\cong\operatorname{Nat}(F,G)/(K(F,G)+\operatorname{range}(-\gg\beta))\).

**Context.** The actual range identity and native third isomorphism
theorem construct the chart. A desired cokernel isomorphism is not a premise.

Source: derived here. -/
def postcompCokernelChart (β : G ⟶ G) :
    (Class F G ⧸ (postcomp (F := F) β).range) ≃ₗ[ℤ]
      ((F ⟶ G) ⧸ (vanishingKernel F G ⊔
        (CategoryTheory.Linear.rightComp ℤ F β).range)) := by
  rw [range_postcomp_eq_projected_range]
  exact Submodule.quotientQuotientEquivQuotientSup (vanishingKernel F G)
    (CategoryTheory.Linear.rightComp ℤ F β).range

end MathlibExt.FiniteProjectiveCoefficientQuotient
