/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kaplansky's zero-divisor conjecture
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.KaplanskyZeroDivisorWanted

/-- The group algebra over a field of an ordinary torsion-free group has no
nonzero zero divisors. -/
def conjecture : Prop :=
  ∀ (K G : Type*) [Field K] [Group G],
    (∀ g : G, ∀ n : ℕ, 0 < n → g ^ n = 1 → g = 1) →
    NoZeroDivisors (MonoidAlgebra K G)

/--
Claimed not to hold (unrefereed): Torsion-free finitely presented G with zero divisors in F_2[G]; also
torsion-free hyperbolic G with zero divisors in F_p[G] for every prime p. Target quantifies over
all fields, so one field suffices. Mghirbi-Douglas (Lean for every p) and Jaikin-Zapirain
expositions independent of OpenAI; public Lean audit found the zero-divisor group conditions
faithful. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: Nidhal Mghirbi and Seth Douglas, Kaplansky's conjectures fail for
torsion-free hyperbolic groups in positive characteristic (2026),
https://arxiv.org/abs/2611.04599; Andrei Jaikin-Zapirain, A Note on the OpenAI Construction of
Counterexamples to the Kaplansky Direct-Finiteness Conjecture (2026),
https://arxiv.org/abs/2611.08268. Moved from `OpenConjectures/Algebra/KaplanskyZeroDivisor`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KaplanskyZeroDivisorWanted
