/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeSnakeFunctorTransformations

/-!
# Coherence of native snake transport under exact functor composition

For finite-exact additive \(F:C\to E\), \(G:E\to T\), mapping an actual native
snake input directly through \(FG\) and mapping in two stages have the same
original rows and vertical maps. The identity row maps give an actual
isomorphism of native inputs, and the positive boundaries agree.

The native kernel and cokernel preservation charts also compose coherently.
These are equalities of existing native comparison isomorphisms; no new
kernel/cokernel factory or connecting-value premise is introduced.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE uT vT

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {T : Type uT} [Category.{vT} T] [Abelian T]
  (S : SnakeInput C) (F : C ⥤ E) (G : E ⥤ T)
  [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **The actual direct and two-stage native snake inputs agree by identity rows.**
For abelian \(C,E,T\), finite-exact additive \(F,G\), and actual input \(S\),
\[
\operatorname{map}(S,FG)\cong\operatorname{map}(\operatorname{map}(S,F),G).
\]
All four endpoint row isomorphisms are identities on the literal functor
composition objects; native chosen universal-property data are retained.

Source: derived here. -/
def mapFiniteExactCompIso : S.mapFiniteExact (F ⋙ G) ≅ (S.mapFiniteExact F).mapFiniteExact G where
  hom :=
    { f₀ := 𝟙 _
      f₁ := 𝟙 _
      f₂ := 𝟙 _
      f₃ := 𝟙 _
      comm₀₁ := by simp
      comm₁₂ := by simp
      comm₂₃ := by simp }
  inv :=
    { f₀ := 𝟙 _
      f₁ := 𝟙 _
      f₂ := 𝟙 _
      f₃ := 𝟙 _
      comm₀₁ := by simp
      comm₁₂ := by simp
      comm₂₃ := by simp }
  hom_inv_id := by apply ShortComplex.SnakeInput.Hom.ext <;> simp
  inv_hom_id := by apply ShortComplex.SnakeInput.Hom.ext <;> simp

/-- **Direct and two-stage native positive boundaries agree.**
For \(S,F,G\) under the displayed finite-exact hypotheses,
\[
\delta_{FG}=\delta_{G(FS)}.
\]
The equation is native snake naturality under the actual identity-row comparison.

Source: derived here. -/
theorem mapFiniteExactComp_δ :
    (S.mapFiniteExact (F ⋙ G)).δ = ((S.mapFiniteExact F).mapFiniteExact G).δ := by
  have hδ := naturality_δ (S.mapFiniteExactCompIso F G).hom
  simpa [mapFiniteExactCompIso] using hδ

/-- **Two-stage transport has the original composite functor value.**
For \(S,F,G\),
\[
\delta_{G(FS)}=G(F(S.\delta)).
\]
No compatibility square or infinite exactness assumption was added.

Source: derived here. -/
theorem mapFiniteExactComp_original_δ :
    ((S.mapFiniteExact F).mapFiniteExact G).δ = G.map (F.map S.δ) := by
  rw [← (S.mapFiniteExact F).mapFiniteExact_δ G, ← S.mapFiniteExact_δ F]

end CategoryTheory.ShortComplex.SnakeInput

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {T : Type uT} [Category.{vT} T] [Abelian T]
  (F : C ⥤ E) (G : E ⥤ T) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Native kernel comparisons compose coherently.** For an actual
\(f:X\to Y\) in abelian \(C\) and finite-exact additive \(F,G\),
\[
K_{FG}(f)=G(K_F(f))K_G(F(f)).
\]
Both sides are existing native kernel-preservation isomorphisms from
\(G(F(\ker f))\) to the same chosen \(\ker G(F(f))\).

Source: derived here. -/
theorem nativeKernelIso_comp {X Y : C} (f : X ⟶ Y) :
    PreservesKernel.iso (F ⋙ G) f =
      G.mapIso (PreservesKernel.iso F f) ≪≫ PreservesKernel.iso G (F.map f) := by
  apply Iso.ext
  apply (cancel_mono (kernel.ι ((F ⋙ G).map f))).1
  change (PreservesKernel.iso (F ⋙ G) f).hom ≫ kernel.ι ((F ⋙ G).map f) =
    (G.map (PreservesKernel.iso F f).hom ≫ (PreservesKernel.iso G (F.map f)).hom) ≫
      kernel.ι (G.map (F.map f))
  simp only [PreservesKernel.iso_hom, Category.assoc, kernelComparison_comp_ι]
  rw [← G.map_comp, kernelComparison_comp_ι]
  rfl

/-- **Native quotient comparisons compose coherently.** For \(f:X\to Y\)
in abelian \(C\) and the displayed finite-exact additive \(F,G\),
\[
C_{FG}(f)=G(C_F(f))C_G(F(f)).
\]
The equality is proved by the actual original quotient projection, preserving
both chosen native cokernels and their representatives.

Source: derived here. -/
theorem nativeCokernelIso_comp {X Y : C} (f : X ⟶ Y) :
    PreservesCokernel.iso (F ⋙ G) f =
      G.mapIso (PreservesCokernel.iso F f) ≪≫ PreservesCokernel.iso G (F.map f) := by
  apply Iso.ext
  apply (cancel_epi ((F ⋙ G).map (cokernel.π f))).1
  change (F ⋙ G).map (cokernel.π f) ≫ (PreservesCokernel.iso (F ⋙ G) f).hom =
    G.map (F.map (cokernel.π f)) ≫
      (G.map (PreservesCokernel.iso F f).hom ≫ (PreservesCokernel.iso G (F.map f)).hom)
  rw [PreservesCokernel.π_iso_hom, ← Category.assoc, ← G.map_comp,
    PreservesCokernel.π_iso_hom, PreservesCokernel.π_iso_hom]

end CategoryTheory.Limits
