/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source record `ALG-003`
# Köthe's conjecture

G. Köthe (1930); stated in arXiv:1912.12159 (Self-injective von Neumann regular rings and Köthe's
Conjecture), Introduction.
-/
module

public import Mathlib.RingTheory.TwoSidedIdeal.Lattice
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Algebra.KoetheConjectureWanted

/-- Köthe's conjecture: a ring with no nonzero nil two-sided ideal has no nonzero nil one-sided
(left or right) ideal. One-sided ideals are additive subgroups closed under multiplication on one
side. Stated for unital associative rings, which is equivalent to the original non-unital
formulation (Dorroh extension; Lam, First Course, 10.28). -/
def conjecture : Prop :=
  ∀ (R : Type) [Ring R],
    (∀ I : TwoSidedIdeal R, (∀ x ∈ I, IsNilpotent x) → I = ⊥) →
    ∀ L : AddSubgroup R, ((∀ r x : R, x ∈ L → r * x ∈ L) ∨ (∀ r x : R, x ∈ L → x * r ∈ L)) →
      (∀ x ∈ L, IsNilpotent x) → L = ⊥

-- Carried source audit `ALG-003` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): Explicit counterexample (via Krempa's matrix form) plus a second independent
construction. Ring theorists Boehmler, Marczinzik co-authors; Greenfeld-King-Vendramin
independent. Krempa equivalence is classical; target is the one-sided nil ideal form. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: Tom Adamczewski, Bernhard Boehmler and Rene Marczinzik, A counterexample to Koethe's
conjecture and a question of Rowen (2026), https://arxiv.org/abs/2609.07996; B. Greenfeld, B.
King and L. Vendramin, The Koethe conjecture via point modules (2026),
https://arxiv.org/abs/2609.15080. Moved from `OpenConjectures/Algebra/KoetheConjecture`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Algebra.KoetheConjectureWanted
