/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kaplansky's idempotent conjecture
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.KaplanskyIdempotentWanted

/-- **Kaplansky's idempotent conjecture**: a group algebra of a torsion-free
group has no nontrivial idempotents. -/
def conjecture : Prop :=
  ∀ (K G : Type*) [Field K] [Group G],
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    ∀ (a : MonoidAlgebra K G), IsIdempotentElem a → a = 0 ∨ a = 1

/--
Claimed not to hold (unrefereed): Target is over every field. Direct-finiteness failure ab=1!=ba gives the
nontrivial idempotent 1-ba; Mghirbi-Douglas state the nontrivial idempotent explicitly for
torsion-free G over F_p. The characteristic-zero case is claimed proved (OpenAI family 207) and
does not rescue the all-fields target. Polarity depends only on the positive-characteristic
counterexample. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: Nidhal Mghirbi and Seth Douglas, Kaplansky's conjectures
fail for torsion-free hyperbolic groups in positive characteristic (2026),
https://arxiv.org/abs/2611.04599. Moved from `OpenConjectures/Algebra/KaplanskyIdempotent`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KaplanskyIdempotentWanted
