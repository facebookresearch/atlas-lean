/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Kourovka Notebook 21, Problem 15
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka21Problem15Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-21.15`), CC BY 4.0. -/
/-- The relations of two copies of `Sym(Ω)` amalgamated along `B`: both multiplication tables
and the identification of the two copies of each `b ∈ B`. -/
def amalgamRel (Ω : Type) (B : Subgroup (Equiv.Perm Ω)) :
    Set (FreeGroup (Equiv.Perm Ω ⊕ Equiv.Perm Ω)) :=
  { w |
    (∃ x y : Equiv.Perm Ω,
      w = FreeGroup.of (Sum.inl x) * FreeGroup.of (Sum.inl y) * (FreeGroup.of (Sum.inl (x *
        y)))⁻¹) ∨
    (∃ x y : Equiv.Perm Ω,
      w = FreeGroup.of (Sum.inr x) * FreeGroup.of (Sum.inr y) * (FreeGroup.of (Sum.inr (x *
        y)))⁻¹) ∨
    (∃ b : Equiv.Perm Ω, b ∈ B ∧
      w = FreeGroup.of (Sum.inl b) * (FreeGroup.of (Sum.inr b))⁻¹) }

/-- The free product of two copies of `Sym(Ω)` amalgamated along `B`. -/
abbrev AmalgamatedFreeProduct (Ω : Type) (B : Subgroup (Equiv.Perm Ω)) : Type :=
  (FreeGroup (Equiv.Perm Ω ⊕ Equiv.Perm Ω) ⧸ Subgroup.normalClosure (amalgamRel Ω B))

/-- For infinite `Ω`, the free product of two copies of `Sym(Ω)` amalgamated along any `B`
embeds in `Sym(Ω)`. -/
def conjecture : Prop :=
  ∀ (Ω : Type) [Infinite Ω] (B : Subgroup (Equiv.Perm Ω)),
    ∃ (f : AmalgamatedFreeProduct Ω B →* Equiv.Perm Ω), Function.Injective f

-- Carried source audit `UM-00002524-Q001` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): The Lean conjecture asserts an embedding for every infinite Ω and every subgroup
B; Corson's argument refutes it with Ω countable (e.g. ℕ : Type) and a non-Borel B. The Notebook
marks 21.15 with ∗ (solved), not ♯ (unconfirmed AI-proposed). The Lean amalgamRel presents the
amalgamated free product correctly: both copies' multiplication tables plus identification of
each b ∈ B. Single target, refuted. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: E. I. Khukhro, V. D. Mazurov (eds.),
Unsolved Problems in Group Theory. The Kourovka Notebook, arXiv:1401.0300v50, Problem 21.15,
https://arxiv.org/abs/1401.0300v50; S. M. Corson, solution of Kourovka Problem 21.15 (2026),
https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/03/solution-of-21.15.pdf.
Moved from `OpenConjectures/GroupTheory/Kourovka21Problem15`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.Kourovka21Problem15Wanted
