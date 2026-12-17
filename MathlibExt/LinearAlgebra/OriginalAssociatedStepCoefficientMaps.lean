/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual maps of original submodule quotients

For supplied original filtration submodules, an actual linear coefficient map
restricts to the upper step and descends by the lower step. The resulting map is
computed on original representatives. Identities and composition require only the
actual submodule preservation conditions; no graded isomorphism is supplied as
an expected outcome.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace Submodule

universe uR u v w

variable {R : Type uR} [Ring R]
    {M : Type u} [AddCommGroup M] [Module R M]
    {N : Type v} [AddCommGroup N] [Module R N]
    {O : Type w} [AddCommGroup O] [Module R O]

/-- **Original lower step inside an upper filtration step.**

For supplied \(P,Q\subseteq M\), pull \(Q\) back along \(P\hookrightarrow M\).
When \(Q\le P\), this is the original lower step viewed inside \(P\).

Source: derived here.
-/
abbrev originalStepSubmodule (P Q : Submodule R M) : Submodule R P := Q.comap P.subtype

/-- **Actual coefficient map on the original upper step.**

For \(f:M\to N\), assume \(f(P)\subseteq P'\); restrict the actual map
as \(f_P:P\to P'\), retaining its original values.

Source: derived here.
-/
def originalStepMap (f : M →ₗ[R] N) (P : Submodule R M) (P' : Submodule R N)
    (hP : P ≤ P'.comap f) : P →ₗ[R] P' :=
  (f.comp P.subtype).codRestrict P' (fun x => hP x.property)

/-- **Original upper-step map retains its actual coefficient value.**

For \(x\in P\), the underlying target value is exactly \(f(x)\).

Source: derived here.
-/
@[simp]
theorem originalStepMap_val (f : M →ₗ[R] N) (P : Submodule R M) (P' : Submodule R N)
    (hP : P ≤ P'.comap f) (x : P) :
    (originalStepMap f P P' hP x : N) = f x.val := rfl

/-- **Actual step map preserves the original lower step.**

If \(f(Q)\subseteq Q'\), the actual upper-step restriction sends
\(Q\cap P\) into \(Q'\cap P'\).

Source: derived here.
-/
theorem originalStepMap_lower_le (f : M →ₗ[R] N)
    (P Q : Submodule R M) (P' Q' : Submodule R N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    originalStepSubmodule P Q ≤
      (originalStepSubmodule P' Q').comap (originalStepMap f P P' hP) := by
  intro x hx
  exact hQ hx

/-- **Actual coefficient map of original associated-step quotients.**

For the supplied original steps, use the native quotient map
\(P/(Q\cap P)\to P'/(Q'\cap P')\), induced by the actual \(f_P\).

Source: derived here.
-/
def originalAssociatedStepMap (f : M →ₗ[R] N)
    (P Q : Submodule R M) (P' Q' : Submodule R N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) :
    P ⧸ originalStepSubmodule P Q →ₗ[R] P' ⧸ originalStepSubmodule P' Q' :=
  Submodule.mapQ (originalStepSubmodule P Q) (originalStepSubmodule P' Q')
    (originalStepMap f P P' hP) (originalStepMap_lower_le f P Q P' Q' hP hQ)

/-- **Original associated-step map keeps its original representative.**

The original class \([x]\), \(x\in P\), is sent to the class of the
actual restricted coefficient value \([f_P(x)]\).

Source: derived here.
-/
@[simp]
theorem originalAssociatedStepMap_mk (f : M →ₗ[R] N)
    (P Q : Submodule R M) (P' Q' : Submodule R N)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f) (x : P) :
    originalAssociatedStepMap f P Q P' Q' hP hQ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (originalStepMap f P P' hP x) := rfl

/-- **Original associated-step identity map.**

The actual map of any supplied filtration step induced by \(1_M\) is identity.

Source: derived here.
-/
theorem originalAssociatedStepMap_id (P Q : Submodule R M) :
    originalAssociatedStepMap LinearMap.id P Q P Q (by simpa) (by simpa) = LinearMap.id := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective x
  rfl

/-- **Actual associated-step maps compose in original diagram order.**

For coefficient maps \(M\xrightarrow fN\xrightarrow gO\) preserving
both supplied steps, the map of \(f\,;\,g\) is the composition of their
actual associated-step maps.

Source: derived here.
-/
theorem originalAssociatedStepMap_comp
    (f : M →ₗ[R] N) (g : N →ₗ[R] O)
    (P Q : Submodule R M) (P' Q' : Submodule R N) (P'' Q'' : Submodule R O)
    (hP : P ≤ P'.comap f) (hQ : Q ≤ Q'.comap f)
    (hP' : P' ≤ P''.comap g) (hQ' : Q' ≤ Q''.comap g) :
    originalAssociatedStepMap (g.comp f) P Q P'' Q''
      (fun _ hx => hP' (hP hx)) (fun _ hx => hQ' (hQ hx)) =
        (originalAssociatedStepMap g P' Q' P'' Q'' hP' hQ').comp
          (originalAssociatedStepMap f P Q P' Q' hP hQ) := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective x
  rfl

end Submodule
