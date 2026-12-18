/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderCoefficientClasses

/-!
# Actual coefficient-kernel filtration under successive readers

For additive readers $P:E'\to Z$ and $Q:Z\to Y$, postread original model
values vanish under $Q\circ P$ whenever they vanish under $P$. The native
model-value kernels therefore form an actual inclusion. The corresponding
postread relative derived coefficient kernels have the same inclusion by
their original native-resolution equality criterion.

This is information loss under further reading, not faithfulness or exactness
of the readers. Original nonzero comparisons can enter the enlarged kernel.
All category and morphism universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ uY vY

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
  {Y : Type uY} [Category.{vY} Y] [Preadditive Y]
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T : C ⥤ E) (T' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')
  (P : E' ⥤ Z) [P.Additive] (Q : Z ⥤ Y) [Q.Additive]

/-- **Successive original model readers have the actual composition law.**
Each component for $Q\circ P$ is $Q$ applied to its component for $P$.
The statement retains the original coefficient and native target resolution.

Source: derived here. -/
theorem fixedReaderPostreaderModelValues_comp_app
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') (I : A)
    (R : Φ'.RightResolution (Γ.functor.obj (Φ.functor.obj I))) :
    fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' (P ⋙ Q) μ I R =
      Q.map (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P μ I R) := by
  rfl

/-- **The actual original model-value kernel can only grow under further additive reading.**
If all $P$-read model coefficients vanish, applying $Q$ keeps them zero.
No faithfulness, exactness or desired derived-kernel inclusion is a premise.

Source: derived here. -/
theorem fixedReaderPostreaderModelValues_ker_le_comp :
    (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker ≤
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' (P ⋙ Q)).ker := by
  intro μ hμ
  change fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P μ = 0 at hμ
  change fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' (P ⋙ Q) μ = 0
  funext I R
  have hr := congrArg (fun values => values I R) hμ
  change Q.map (P.map (μ.app (Φ.functor.obj I) ≫ T'.map R.w)) = 0
  rw [hr, Functor.map_zero]

include h' in
/-- **The postread relative derived coefficient kernel grows by the same actual inclusion.**
The original native-resolution kernel equality identifies the derived kernels
with the model-value kernels. Their inclusion is therefore earned from the
successive reader maps, without assuming a derived reflection or exactness outcome.

Source: derived here. -/
theorem fixedReaderPostreaderDerivedCoefficient_ker_le_comp :
    (fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h P).ker ≤
      (fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h (P ⋙ Q)).ker := by
  rw [fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values Γ L L' B ω T T' H Φ h Φ' h' P,
    fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values Γ L L' B ω T T' H Φ h Φ' h' (P ⋙ Q)]
  exact fixedReaderPostreaderModelValues_ker_le_comp Γ T T' H Φ Φ' P Q

/-- **A faithful further reader detects the preceding original model-value kernel.**
When $Q$ is faithful, vanishing of the $Q\circ P$ model values implies
vanishing of the $P$ model values by native map injectivity. This hypothesis
is explicit and is not attributed to a nonflat tensor reader.

Source: derived here. -/
theorem fixedReaderPostreaderModelValues_ker_eq_comp_of_faithful [Q.Faithful] :
    (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker =
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' (P ⋙ Q)).ker := by
  apply le_antisymm (fixedReaderPostreaderModelValues_ker_le_comp Γ T T' H Φ Φ' P Q)
  intro μ hμ
  change fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' (P ⋙ Q) μ = 0 at hμ
  change fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P μ = 0
  funext I R
  apply Q.map_injective
  have hr := congrArg (fun values => values I R) hμ
  simpa only [Functor.map_zero] using hr

include h' in
/-- **Faithfulness of the further reader gives equality of the actual derived coefficient kernels.**
The original model-value equality and native resolution detection transfer
the faithful-reader conclusion to the postread derived coefficients.

Source: derived here. -/
theorem fixedReaderPostreaderDerivedCoefficient_ker_eq_comp_of_faithful [Q.Faithful] :
    (fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h P).ker =
      (fixedReaderPostreaderDerivedCoefficientHom Γ L L' B ω T T' H Φ h (P ⋙ Q)).ker := by
  rw [fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values Γ L L' B ω T T' H Φ h Φ' h' P,
    fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values Γ L L' B ω T T' H Φ h Φ' h' (P ⋙ Q)]
  exact fixedReaderPostreaderModelValues_ker_eq_comp_of_faithful Γ T T' H Φ Φ' P Q

end CategoryTheory.Functor
