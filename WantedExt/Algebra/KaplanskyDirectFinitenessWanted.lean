/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kaplansky direct finiteness conjecture
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.KaplanskyDirectFinitenessWanted

/-!
Kaplansky's direct finiteness conjecture (Remark 4.2 of Ceccherini-Silberstein,
Coornaert, and Phung, "First-order model theory and Kaplansky's stable finiteness
conjecture for surjunctive groups", Groups Geom. Dyn. 19 (2025), 495-503):
the group ring `K[G]` is directly finite for every group `G` and every field `K`,
i.e. `a * b = 1` implies `b * a = 1`. The paper proves this for surjunctive groups;
the unrestricted assertion remains open, so no torsion-free or surjunctive
hypothesis is included here. Formalized with Mathlib's canonical `MonoidAlgebra K G`.
-/

/-- Kaplansky's direct finiteness conjecture: every group ring over a field is
directly finite. -/
def conjecture : Prop :=
  ∀ (K : Type*) [Field K] (G : Type*) [Group G] (a b : MonoidAlgebra K G),
    a * b = 1 → b * a = 1

/--
Claimed not to hold (unrefereed): ab=1, ba!=1 in F_p[G] for torsion-free hyperbolic G (every p) and in char 2
(OpenAI). Target is over every field and group. Human exposition by A. Jaikin-Zapirain plus
independent Lean-formalized construction. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: Andrei Jaikin-Zapirain, A Note on the
OpenAI Construction of Counterexamples to the Kaplansky Direct-Finiteness Conjecture (2026),
https://arxiv.org/abs/2611.08268; Nidhal Mghirbi and Seth Douglas, Kaplansky's conjectures fail
for torsion-free hyperbolic groups in positive characteristic (2026),
https://arxiv.org/abs/2611.04599. Moved from
`OpenConjectures/Algebra/KaplanskyDirectFiniteness`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KaplanskyDirectFinitenessWanted
