/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.FunctorCentralizerHomInvariants
public import MathlibExt.CategoryTheory.Preadditive.WeightedRetractEndCompression

/-!
# Functor transport of the original retract centralizer action

For a native retract \(r:X\triangleleft Y\) in a preadditive category, write
\(i:X\to Y\), \(t:Y\to X\), with \(i\gg t=1_X\), and let \(p=t\gg i\).
An additive functor \(F:C\to D\) sends the original projector to the
projector of the native mapped retract. It also commutes with the existing
additive compression \(a\mapsto i\gg a\gg t\), without any commutation
condition on \(a\).

Restricting to \(C(p)\) gives a square of actual ring homomorphisms between
the existing centralizer compression actions. The projector, compression,
and native mapped retract keep their canonical definitions. The object and
hom universes of \(C,D\) are independent; no exactness or faithfulness is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits.WeightedKernel

namespace CategoryTheory.Functor

universe uC vC uD vD uE vE

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  (F : C ⥤ D) [F.Additive] {X Y : C} (r : Retract X Y)

/-- **An additive functor maps the original retract projector.**
For \(r:X\triangleleft Y\), the canonical ring map sends \(t\gg i\) to
the projector of the native retract \(F(r)\).

Source: derived here. -/
theorem map_retractEndProjector :
    F.mapEndRingHom Y (retractEndProjector r) = retractEndProjector (r.map F) := by
  apply End.homEquiv.injective
  change F.map (r.r ≫ r.i) = F.map r.r ≫ F.map r.i
  exact F.map_comp r.r r.i

/-- **The original additive compression commutes with every additive functor.**
For any \(a\in\operatorname{End}(Y)\), mapping \(i\gg a\gg t\) equals
compressing \(F(a)\) along \(F(r)\). No centralizer membership is required here.

Source: derived here. -/
theorem map_retractEndCompression (a : End Y) :
    F.mapEndRingHom X (retractEndCompression r a) =
      retractEndCompression (r.map F) (F.mapEndRingHom Y a) := by
  apply End.homEquiv.injective
  change F.map (r.i ≫ a.asHom ≫ r.r) =
    F.map r.i ≫ F.map a.asHom ≫ F.map r.r
  rw [F.map_comp, F.map_comp]

/-- **The original projector centralizer maps to the mapped projector centralizer.**
For additive \(F\) and \(r:X\triangleleft Y\), this restriction sends
\(C(t\gg i)\) to \(C(F(t)\gg F(i))\) by the original endomorphism-ring map.

Source: derived here. -/
def mapRetractCentralizer :
    Subring.centralizer ({retractEndProjector r} : Set (End Y)) →+*
      Subring.centralizer
        ({retractEndProjector (r.map F)} : Set (End (F.obj Y))) :=
  (F.mapEndRingHom Y).restrict _ _ (by
    intro z hz
    have h := (F.mapCentralizer (retractEndProjector r) ⟨z, hz⟩).property
    rwa [map_retractEndProjector F r] at h)

/-- **A transported retract coefficient keeps its original mapped endomorphism.**
For \(a\in C(p)\), its ambient image is \(F_*(a)\).

Source: derived here. -/
@[simp]
theorem mapRetractCentralizer_coe
    (a : Subring.centralizer ({retractEndProjector r} : Set (End Y))) :
    (mapRetractCentralizer F r a : End (F.obj Y)) = F.mapEndRingHom Y a.val := rfl

/-- **The mapped centralizer compression square commutes.**
For \(a\in C(p)\), applying \(F\) to the canonical compressed coefficient
equals the canonical compression of its transported centralizer coefficient.

Source: derived here. -/
theorem map_retractCentralizerAction
    (a : Subring.centralizer ({retractEndProjector r} : Set (End Y))) :
    F.mapEndRingHom X (retractCentralizerAction r a) =
      retractCentralizerAction (r.map F) (mapRetractCentralizer F r a) := by
  change F.mapEndRingHom X (retractEndCompression r a.val) =
    retractEndCompression (r.map F) (F.mapEndRingHom Y a.val)
  exact map_retractEndCompression F r a.val

/-- **The whole ring-homomorphism square of compressed coefficients commutes.**
The canonical map \(\operatorname{End}(X)\to\operatorname{End}(F(X))\)
and the two original centralizer actions agree on every coefficient in \(C(p)\).

Source: derived here. -/
theorem map_retractCentralizerAction_ringHom :
    (F.mapEndRingHom X).comp (retractCentralizerAction r) =
      (retractCentralizerAction (r.map F)).comp (mapRetractCentralizer F r) := by
  ext a : 1
  exact map_retractCentralizerAction F r a

/-- **Two ordered functors transport a retract coefficient by their composite.**
For additive \(C\xrightarrow F D\xrightarrow G E\), mapping a coefficient
of \(C(p)\) first through \(F\) and then through \(G\) equals its direct image.

Source: derived here. -/
theorem mapRetractCentralizer_comp (G : D ⥤ E) [G.Additive] :
    mapRetractCentralizer (F ⋙ G) r =
      (mapRetractCentralizer G (r.map F)).comp (mapRetractCentralizer F r) := by
  ext a : 1
  apply Subtype.ext
  rfl

/-- **Identity functor transport fixes every original retract coefficient.**
For the identity functor on \(C\), the centralizer restriction is the identity
of \(C(t\gg i)\), with the native identity mapped retract.

Source: derived here. -/
theorem mapRetractCentralizer_id :
    mapRetractCentralizer (𝟭 C) r =
      RingHom.id (Subring.centralizer ({retractEndProjector r} : Set (End Y))) := by
  ext a : 1
  apply Subtype.ext
  rfl

/-- **A faithful functor reflects equality of transported retract coefficients.**
If \(F\) is faithful, the ring map on the original centralizer \(C(p)\)
is injective, independently of whether it preserves kernels or cokernels.

Source: derived here. -/
theorem mapRetractCentralizer_injective [F.Faithful] :
    Function.Injective (mapRetractCentralizer F r) := by
  intro a b h
  apply Subtype.ext
  apply End.homEquiv.injective
  apply F.map_injective
  exact congrArg (fun z => (z : End (F.obj Y)).asHom) h

end CategoryTheory.Functor
