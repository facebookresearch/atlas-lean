/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Bundled

/-! # Joint homomorphisms of finite structures -/

@[expose] public section

universe u v w

namespace FirstOrder.Language

/-- A class `C` of finite first-order structures has the **joint homomorphism property** if any two
members admit homomorphisms into a common member of `C`. Neither map is required to be injective.
For hereditary classes in a relational language this is the property considered by Braunfeld;
hereditariness is a hypothesis on the class, not part of the property.

Source: S. Braunfeld, *The undecidability of joint embedding and joint homomorphism for hereditary
graph classes*, [arXiv:1903.11932v4](https://arxiv.org/abs/1903.11932v4), Section 5, p. 12. -/
def HasJointHomomorphismProperty {L : Language.{u, v}}
    (C : Set {M : CategoryTheory.Bundled.{w} L.Structure // Finite M}) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, ∃ D ∈ C, Nonempty (A.1 →[L] D.1) ∧ Nonempty (B.1 →[L] D.1)

end FirstOrder.Language
