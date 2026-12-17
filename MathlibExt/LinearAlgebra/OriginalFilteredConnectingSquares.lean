/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.OriginalAssociatedStepCoefficientMaps

/-!
# Actual connecting maps descend to original filtration quotients

All ambient modules, filtration submodules and connecting maps are supplied
linear data. Actual preservation of the source and target upper and lower steps
allows the native quotient construction. A genuine coefficient-natural square
descends to the actual original associated-step square. This does not assume a
spectral-sequence interpretation or an expected graded isomorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Submodule

universe uR u v w t

variable {R : Type uR} [Ring R]
    {A : Type u} [AddCommGroup A] [Module R A]
    {B : Type v} [AddCommGroup B] [Module R B]
    {A' : Type w} [AddCommGroup A'] [Module R A']
    {B' : Type t} [AddCommGroup B'] [Module R B']

/-- **Original filtered connecting map.**

An actual linear map \(δ:A\to B\) preserving both supplied steps
\(P\to U\), \(Q\to V\) induces \(P/(Q\cap P)\to U/(V\cap U)\).

Source: derived here.
-/
abbrev originalFilteredConnectingMap (δ : A →ₗ[R] B)
    (P Q : Submodule R A) (U V : Submodule R B)
    (hP : P ≤ U.comap δ) (hQ : Q ≤ V.comap δ) :=
  originalAssociatedStepMap δ P Q U V hP hQ

/-- **The actual filtered connecting map retains its original representative.**

The original class of \(x\in P\) is sent to the actual class of \(δ(x)\)
in the target upper step.

Source: derived here.
-/
@[simp]
theorem originalFilteredConnectingMap_mk (δ : A →ₗ[R] B)
    (P Q : Submodule R A) (U V : Submodule R B)
    (hP : P ≤ U.comap δ) (hQ : Q ≤ V.comap δ) (x : P) :
    originalFilteredConnectingMap δ P Q U V hP hQ (Quotient.mk x) =
      Quotient.mk (originalStepMap δ P U hP x) := rfl

/-- **Actual coefficient-natural connecting square descends to associated steps.**

For actual maps \(δ:A\to B\), \(δ':A'\to B'\), \(f:A\to A'\),
\(g:B\to B'\) with \(g(δx)=δ'(fx)\), suppose every map preserves the
specified upper and lower steps. The corresponding native quotient maps form
the same actual square on original associated-step quotients.

Source: derived here.
-/
theorem originalFilteredConnectingSquare
    (δ : A →ₗ[R] B) (δ' : A' →ₗ[R] B') (f : A →ₗ[R] A') (g : B →ₗ[R] B')
    (P Q : Submodule R A) (U V : Submodule R B)
    (P' Q' : Submodule R A') (U' V' : Submodule R B')
    (hδP : P ≤ U.comap δ) (hδQ : Q ≤ V.comap δ)
    (hδP' : P' ≤ U'.comap δ') (hδQ' : Q' ≤ V'.comap δ')
    (hfP : P ≤ P'.comap f) (hfQ : Q ≤ Q'.comap f)
    (hgU : U ≤ U'.comap g) (hgV : V ≤ V'.comap g)
    (hcomm : ∀ x : A, g (δ x) = δ' (f x)) :
    (originalAssociatedStepMap g U V U' V' hgU hgV).comp
      (originalFilteredConnectingMap δ P Q U V hδP hδQ) =
        (originalFilteredConnectingMap δ' P' Q' U' V' hδP' hδQ').comp
          (originalAssociatedStepMap f P Q P' Q' hfP hfQ) := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective x
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact hcomm x.val

/-- **Actual connecting maps descend to plain original quotients.**

For actual \(δ:A\to B\) with \(δ(Q)\subseteq V\), the native map
\(A/Q\to B/V\) retains original representatives.

Source: derived here.
-/
abbrev originalConnectingQuotientMap (δ : A →ₗ[R] B)
    (Q : Submodule R A) (V : Submodule R B) (hQ : Q ≤ V.comap δ) :=
  Submodule.mapQ Q V δ hQ

/-- **The actual coefficient-natural square descends to plain quotients.**

For the same actual commutative square and lower-step preservation, its native
maps on \(A/Q\), \(A'/Q'\), \(B/V\), \(B'/V'\) commute.

Source: derived here.
-/
theorem originalConnectingQuotientSquare
    (δ : A →ₗ[R] B) (δ' : A' →ₗ[R] B') (f : A →ₗ[R] A') (g : B →ₗ[R] B')
    (Q : Submodule R A) (V : Submodule R B)
    (Q' : Submodule R A') (V' : Submodule R B')
    (hδQ : Q ≤ V.comap δ) (hδQ' : Q' ≤ V'.comap δ')
    (hfQ : Q ≤ Q'.comap f) (hgV : V ≤ V'.comap g)
    (hcomm : ∀ x : A, g (δ x) = δ' (f x)) :
    (Submodule.mapQ V V' g hgV).comp (originalConnectingQuotientMap δ Q V hδQ) =
      (originalConnectingQuotientMap δ' Q' V' hδQ').comp (Submodule.mapQ Q Q' f hfQ) := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective x
  exact congrArg Submodule.Quotient.mk (hcomm x)

end Submodule
