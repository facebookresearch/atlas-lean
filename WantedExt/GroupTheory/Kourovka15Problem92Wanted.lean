/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-15.92`), CC BY 4.0.
# Residually alternating quotients of the triangle groups (2, 3, n)

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 15.92 (J. Wiegold).
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.Basic.Countable.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka15Problem92Wanted

/-- The triangle group `(2, 3, n) = ⟨x, y | x² = y³ = (xy)ⁿ = 1⟩`. -/
abbrev TriangleGroup (n : ℕ) : Type :=
  PresentedGroup ({FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 3, (FreeGroup.of 0 * FreeGroup.of 1) ^ n} :
    Set (FreeGroup (Fin 2)))

/-- A group is residually finite alternating: every non-trivial element survives in some quotient
isomorphic to a finite alternating group `A_m` (a surjective homomorphism onto `A_m` not killing
it). -/
def IsResiduallyAlternating (G : Type) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ (m : ℕ) (f : G →* alternatingGroup (Fin m)),
    Function.Surjective f ∧ f g ≠ 1

/-- Kourovka 15.92: for every `n > 6` the triangle group `(2, 3, n)` has uncountably many
pairwise non-isomorphic homomorphic images that are residually finite alternating groups (as
Brunner, Burns and Wiegold proved for `(2, 3, 30)`). -/
def conjecture : Prop :=
  ∀ n : ℕ, 6 < n → ∃ (I : Type) (N : I → Subgroup (TriangleGroup n)) (hN : ∀ i, (N i).Normal),
    Uncountable I ∧
    (∀ i j, i ≠ j → letI := hN i; letI := hN j;
      IsEmpty ((TriangleGroup n ⧸ N i) ≃* (TriangleGroup n ⧸ N j))) ∧
    ∀ i, letI := hN i; IsResiduallyAlternating (TriangleGroup n ⧸ N i)

-- Carried source audit `KOU-15.92` (see the Moved/ record).

/--
Claimed to hold (unrefereed): Yes (confirmed by D. Kielak). Kourovka Notebook v50 (2 Nov 2026), Problem 15.92
marked solved: see note; entry status dated 2026-10-20 cites the v48 (6 Oct) revision. This
records external mathematics; no external Lean proof was replayed or imported by this migration.
Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2 November 2026),
https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka15Problem92`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.GroupTheory.Kourovka15Problem92Wanted
