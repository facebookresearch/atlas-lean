/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Part

@[expose] public section

universe u

namespace WantedExt.ComputerScience

/-- Apply two partial values, requiring both arguments and their application to be defined. -/
def applyPart {A : Type u} (app : A → A → Part A) (f x : Part A) : Part A :=
  f.bind fun a => x.bind (app a)

/-- **Partial combinatory algebra.** Define the predicate on partial binary operations on `A`
that holds exactly when there are elements `k` and `s` such that, for all `a`, `b`, and `c`,
`k · a · b` is defined and equals `a`, `s · a · b` is defined, and
`s · a · b · c` is Kleene equal to `(a · c) · (b · c)`.
Application associates to the left and is lifted by `applyPart`, so every subexpression must
be defined. Equality in `Part A` is Kleene equality: the domains are equivalent and the
values agree whenever defined. No decidability or totality of application is required.

Sources: J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in
Logic and the Foundations of Mathematics 152, Elsevier, 2008; J. Longley and D. Normann,
*Higher-Order Computability*, Theory and Applications of Computability, Springer, 2015. -/
def_wanted partialCombinatoryAlgebra (A : Type u) :
    { isPCA : (A → A → Part A) → Prop //
      ∀ app, isPCA app ↔ ∃ k s : A,
        (∀ a b : A, applyPart app (app k a) (Part.some b) = Part.some a) ∧
        (∀ a b : A, (applyPart app (app s a) (Part.some b)).Dom) ∧
        (∀ a b c : A,
          applyPart app (applyPart app (app s a) (Part.some b)) (Part.some c) =
            applyPart app (app a c) (app b c)) }

end WantedExt.ComputerScience
