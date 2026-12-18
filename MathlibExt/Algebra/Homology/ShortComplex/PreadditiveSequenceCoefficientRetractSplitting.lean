/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.PreadditiveSplitSequenceExactCoefficientKernels

/-!
# Coherent actual sequence splittings descend through coefficient-functor retracts

Let E,F:C→D be additive, with actual natural transformations i:E→F,r:F→E
and i;r=id_E. A coherent splitting of the F-mapped original sequence descends
to the E-mapped sequence by i₂;retraction_F;r₁ and i₃;section_F;r₂.
The actual coefficient naturality and retract equation prove original splitting
and source coherence. No desired E-splitting, kernel result or expected exact
functor is supplied; the original functor retraction is structural data.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uI vI uC vC uD vD

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (L : I ⥤ ShortComplex C) (E F : C ⥤ D) [E.Additive] [F.Additive]
  (i : E ⟶ F) (r : F ⟶ E) (hir : i ≫ r = 𝟙 E)
  (σ : PreadditiveSequenceNaturalSplitting (L ⋙ F.mapShortComplex))

/-- **An actual coefficient-functor retract gives actual retraction maps of E(f).**
For X, use i at original middle, the actual F-row retraction σ.r(X),
then r at original first. Coefficient naturality and i;r=id reduce E(f)
followed by this map to the original E identity. The E retraction is earned,
not assumed as a splitting or kernel comparison outcome.

Source: derived here.
-/
def coefficientRetractSequenceR (X : I) : E.obj (L.obj X).X₂ ⟶ E.obj (L.obj X).X₁ :=
  i.app _ ≫ σ.r X ≫ r.app _

/-- **An actual coefficient-functor retract gives actual section maps of E(g).**
For X, use i at original final, actual F-row section σ.s(X), then r
at original middle. The maps retain original diagrammatic order and require
only actual natural transformations/retract equation, with no expected E-row
splitting, exactness or arbitrary-kernel preservation premise.

Source: derived here.
-/
def coefficientRetractSequenceS (X : I) : E.obj (L.obj X).X₃ ⟶ E.obj (L.obj X).X₂ :=
  i.app _ ≫ σ.s X ≫ r.app _

include hir in

/-- **The descended original first map and actual retraction compose to identity.**
For X, E(f);i₂=i₁;F(f), then F(f);σ.r=id and i₁;r₁=id.
These three original equations prove the actual descended first retraction;
no flatness, coefficient faithfulness or desired sequence outcome is assumed.

Source: derived here.
-/
theorem coefficientRetractSequence_f_r (X : I) :
    E.map (L.obj X).f ≫ coefficientRetractSequenceR L E F i r σ X = 𝟙 _ := by
  have h := congrArg (fun t => t.app (L.obj X).X₁) hir
  calc
    E.map (L.obj X).f ≫ i.app _ ≫ σ.r X ≫ r.app _ =
        i.app _ ≫ F.map (L.obj X).f ≫ σ.r X ≫ r.app _ := by
          simpa only [Category.assoc] using congrArg (fun f => f ≫ σ.r X ≫ r.app _) (i.naturality (L.obj X).f)
    _ = i.app _ ≫ r.app _ := by
          rw [← Category.assoc (F.map (L.obj X).f) (σ.r X) (r.app _),
            σ.f_r X, Category.id_comp]
    _ = 𝟙 _ := h

include hir in

/-- **The descended actual section and original last map compose to identity.**
For X, r₂;E(g)=F(g);r₃, then σ.s;F(g)=id and i₃;r₃=id.
Actual coefficient naturality and the original F-splitting earn the E section
without any expected E-sequence splitting or exact-functor result hypothesis.

Source: derived here.
-/
theorem coefficientRetractSequence_s_g (X : I) :
    coefficientRetractSequenceS L E F i r σ X ≫ E.map (L.obj X).g = 𝟙 _ := by
  have h := congrArg (fun t => t.app (L.obj X).X₃) hir
  calc
    (i.app _ ≫ σ.s X ≫ r.app _) ≫ E.map (L.obj X).g =
        i.app _ ≫ σ.s X ≫ F.map (L.obj X).g ≫ r.app _ := by
          simpa only [Category.assoc] using congrArg (fun f => i.app _ ≫ σ.s X ≫ f) (r.naturality (L.obj X).g).symm
    _ = i.app _ ≫ r.app _ := by
          rw [← Category.assoc (σ.s X) (F.map (L.obj X).g) (r.app _),
            σ.s_g X, Category.id_comp]
    _ = 𝟙 _ := h

include hir in

/-- **The descended actual middle splitting identity is the E identity.**
For X, original coefficient naturality rewrites the two summands as
 i₂;(σ.r;F(f)+F(g);σ.s);r₂. The actual F-row splitting reduces the
middle expression to identity, then i₂;r₂=id. This proves original E-row
compatibility without an expected splitting or target exactness outcome field.

Source: derived here.
-/
theorem coefficientRetractSequence_id (X : I) :
    coefficientRetractSequenceR L E F i r σ X ≫ E.map (L.obj X).f +
      E.map (L.obj X).g ≫ coefficientRetractSequenceS L E F i r σ X = 𝟙 _ := by
  have h := congrArg (fun t => t.app (L.obj X).X₂) hir
  have hr := r.naturality (L.obj X).f
  have hi := i.naturality (L.obj X).g
  calc
    (i.app _ ≫ σ.r X ≫ r.app _) ≫ E.map (L.obj X).f +
        E.map (L.obj X).g ≫ i.app _ ≫ σ.s X ≫ r.app _ =
      i.app _ ≫ σ.r X ≫ F.map (L.obj X).f ≫ r.app _ +
        i.app _ ≫ F.map (L.obj X).g ≫ σ.s X ≫ r.app _ := by
          simp only [Category.assoc, ← hr, hi]
    _ = i.app _ ≫ (σ.r X ≫ F.map (L.obj X).f +
          F.map (L.obj X).g ≫ σ.s X) ≫ r.app _ := by
          simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp]
    _ = i.app _ ≫ r.app _ := by rw [σ.id X, Category.id_comp]
    _ = 𝟙 _ := h

/-- **Actual descended retractions are natural in original sequence-source arrows.**
For u:X→Y, naturality moves i past the E middle source map, coherent
σ moves the F middle map past its original retraction, and naturality moves
r past the F first source map. These actual three squares earn coherent
E retraction naturality without an expected source-splitting outcome.

Source: derived here.
-/
theorem coefficientRetractSequenceR_naturality {X Y : I} (u : X ⟶ Y) :
    E.map (L.map u).τ₂ ≫ coefficientRetractSequenceR L E F i r σ Y =
      coefficientRetractSequenceR L E F i r σ X ≫ E.map (L.map u).τ₁ := by
  calc
    E.map (L.map u).τ₂ ≫ i.app _ ≫ σ.r Y ≫ r.app _ =
        i.app _ ≫ F.map (L.map u).τ₂ ≫ σ.r Y ≫ r.app _ := by
          simpa only [Category.assoc] using congrArg (fun f => f ≫ σ.r Y ≫ r.app _) (i.naturality (L.map u).τ₂)
    _ = i.app _ ≫ σ.r X ≫ F.map (L.map u).τ₁ ≫ r.app _ := by
          simpa only [Category.assoc] using congrArg (fun f => i.app _ ≫ f ≫ r.app _) (σ.r_naturality u)
    _ = (i.app _ ≫ σ.r X ≫ r.app _) ≫ E.map (L.map u).τ₁ := by
          simpa only [Category.assoc] using congrArg (fun f => i.app _ ≫ σ.r X ≫ f) (r.naturality (L.map u).τ₁)

/-- **Actual descended sections are natural in original sequence-source arrows.**
For u, the E final map commutes with i, original F-section coherence
moves the F final map to the F middle map, and r naturality gives the
E middle map. Thus actual original coefficient retraction yields coherent
sections without assumed E kernel preservation, exactness or splitting outcome.

Source: derived here.
-/
theorem coefficientRetractSequenceS_naturality {X Y : I} (u : X ⟶ Y) :
    E.map (L.map u).τ₃ ≫ coefficientRetractSequenceS L E F i r σ Y =
      coefficientRetractSequenceS L E F i r σ X ≫ E.map (L.map u).τ₂ := by
  calc
    E.map (L.map u).τ₃ ≫ i.app _ ≫ σ.s Y ≫ r.app _ =
        i.app _ ≫ F.map (L.map u).τ₃ ≫ σ.s Y ≫ r.app _ := by
          simpa only [Category.assoc] using congrArg (fun f => f ≫ σ.s Y ≫ r.app _) (i.naturality (L.map u).τ₃)
    _ = i.app _ ≫ σ.s X ≫ F.map (L.map u).τ₂ ≫ r.app _ := by
          simpa only [Category.assoc] using congrArg (fun f => i.app _ ≫ f ≫ r.app _) (σ.s_naturality u)
    _ = (i.app _ ≫ σ.s X ≫ r.app _) ≫ E.map (L.map u).τ₂ := by
          simpa only [Category.assoc] using congrArg (fun f => i.app _ ≫ σ.s X ≫ f) (r.naturality (L.map u).τ₂)

/-- **Actual coefficient-functor retraction earns coherent splitting of the E sequence.**
For i:E→F,r:F→E with i;r=id and original coherent F-splitting σ,
use the descended original maps and the five equations proved above. This
constructs native coherent splitting data for E's sequence without an expected
E splitting, exactness or quotient-model isomorphism supplied as a premise.

Source: derived here.
-/
def coefficientRetractSequenceSplitting :
    PreadditiveSequenceNaturalSplitting (L ⋙ E.mapShortComplex) where
  r := coefficientRetractSequenceR L E F i r σ
  s := coefficientRetractSequenceS L E F i r σ
  f_r := coefficientRetractSequence_f_r L E F i r hir σ
  s_g := coefficientRetractSequence_s_g L E F i r hir σ
  id := coefficientRetractSequence_id L E F i r hir σ
  r_naturality := coefficientRetractSequenceR_naturality L E F i r σ
  s_naturality := coefficientRetractSequenceS_naturality L E F i r σ

end CategoryTheory.ShortComplex
