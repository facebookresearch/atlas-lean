/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.FixedPoints

/-!
# Abstract interpretation: soundness through a concretization map

Soundness of abstract interpretation with a concretization map alone, with no abstraction map or
Galois connection: if a monotone concretization $\gamma$ from a preordered set of abstract
properties into a complete lattice of concrete properties satisfies the local soundness condition
$F(\gamma(a)) \sqsubseteq \gamma(F^\sharp(a))$ for a monotone concrete transformer $F$ and any
abstract transformer $F^\sharp$, then the concretization of every abstract pre-fixed point is a
concrete pre-fixed point and lies above the least fixed point of $F$. Main's
`Cslib.AbstractInterpretation.abs_lfp_sound` is the form of the soundness of abstract
interpretation with a Galois connection.

## Main results

* `Cslib.AbstractInterpretation.lfp_le_of_concretization_sound`: the concretization of an
  abstract pre-fixed point is a concrete pre-fixed point above the concrete least fixed point.

## References

* P. Cousot and R. Cousot, *Abstract Interpretation Frameworks*, Journal of Logic and Computation
  2(4) (1992), 511–547, as posted by P. Cousot (the version read): Proposition 4.3 (p. 517) with
  its footnote 2, and the soundness relation (4.57) and Proposition 7.3 (p. 541).
* P. Cousot, *Principles of Abstract Interpretation*, MIT Press (2021) (not read).
-/

public section

namespace Cslib.AbstractInterpretation

/-- **Soundness of abstract interpretation through a concretization map.** Let $(C, \sqsubseteq)$
be a complete lattice of concrete properties and $(A, \le)$ a preordered set of abstract properties.
Let $\gamma : A \to C$ be a monotone map, let $F : C \to C$ be monotone, and let
$F^\sharp : A \to A$ be any function such that $F(\gamma(a)) \sqsubseteq \gamma(F^\sharp(a))$ for
every $a \in A$. Then for every $a \in A$ with $F^\sharp(a) \le a$, the concretization $\gamma(a)$
is a pre-fixed point of $F$, $F(\gamma(a)) \sqsubseteq \gamma(a)$, and therefore
$\operatorname{lfp}(F) \sqsubseteq \gamma(a)$, where $\operatorname{lfp}(F)$ is the least fixed
point of $F$.

Source: derived here, for Proposition 4.3 of P. Cousot and R. Cousot, *Abstract Interpretation
Frameworks*, Journal of Logic and Computation 2(4) (1992), 511–547, as posted by P. Cousot (the
version read): Proposition 4.3 (p. 517), whose footnote 2 lets the relation between concrete and
abstract properties be the soundness relation, which (4.57) defines from a concretization function
$\gamma$ by $c \sqsubseteq \gamma(a)$, and its form with a concretization function, Proposition 7.3
(p. 541), which are stated there for the limits of convergent concrete and abstract iteration
sequences, with a basis, an inductive join and the soundness condition kept along the iterates. -/
theorem lfp_le_of_concretization_sound {C A : Type*} [CompleteLattice C] [Preorder A]
    {γ : A → C} (hγ : Monotone γ) (F : C →o C) {Fsharp : A → A}
    (hsound : ∀ a, F (γ a) ≤ γ (Fsharp a)) {a : A} (ha : Fsharp a ≤ a) :
    F (γ a) ≤ γ a ∧ OrderHom.lfp F ≤ γ a := by
  have h : F (γ a) ≤ γ a := (hsound a).trans (hγ ha)
  exact ⟨h, OrderHom.lfp_le F h⟩

end Cslib.AbstractInterpretation
