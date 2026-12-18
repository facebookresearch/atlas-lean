/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# The original derivability witness under a change of target reader

For a localizer morphism $\Phi:A\to C$, the native property $\Phi.\mathrm{Derives}(T)$
means that $T\Phi$ inverts the original weak-equivalence class on $A$.
An arbitrary target functor $H:E\to E'$ preserves those actual isomorphisms.
It therefore gives the corresponding witness for $HT$.

This makes the existing postcomposition resolution-choice API usable with an
explicit public witness. It imposes no exactness or Kan-extension-preservation
condition on $H$. All category universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory

universe uA vA uC vC uE vE uE' vE'

namespace CategoryTheory.LocalizerMorphism.Derives

/-- **The original derivability witness is preserved by every target reader.**
If $\Phi$ is a localizer morphism and $T\Phi$ inverts the original weak
equivalences, then $HT\Phi$ inverts them for any $H:E\to E'$.
The actual mapped isomorphism proves this; no target exactness or expected
derived comparison is assumed.

Source: derived here. -/
theorem postcompose {A : Type uA} [Category.{vA} A]
    {C : Type uC} [Category.{vC} C]
    {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E']
    {W_A : MorphismProperty A} {W_C : MorphismProperty C}
    {Φ : LocalizerMorphism W_A W_C} {T : C ⥤ E}
    (h : Φ.Derives T) (H : E ⥤ E') : Φ.Derives (T ⋙ H) := by
  intro X Y f hf
  letI : IsIso (T.map (Φ.functor.map f)) := h f hf
  change IsIso (H.map (T.map (Φ.functor.map f)))
  infer_instance

end CategoryTheory.LocalizerMorphism.Derives
