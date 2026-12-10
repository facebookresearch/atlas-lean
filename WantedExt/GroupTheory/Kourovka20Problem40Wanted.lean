/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record `KOU-20.40`),
CC BY 4.0.
# Automorphism groups of `κ`-existentially closed groups

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 20.40 (B. Kaya, M. Kuzucuoğlu).

A system over `G` in variables `V` is a set of equations `e = 1` and inequations `e ≠ 1` with
`e` in the free product `G ∗ F(V)` (words with constants from `G`). A group `G` is
`κ`-existentially closed if every system with fewer than `κ` equations and inequations that has a
solution in some group containing `G` (via an embedding) has a solution in `G`. The answer is
affirmative for `λ = κ` (Kaya, Kuzucuoğlu, Longobardi, Maj, 2025).
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Algebra.Group.End
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka20Problem40Wanted

/-- The system `(E, N)` over `G` has a solution in `H` along `ι : G → H`: some assignment of the
variables makes every `e ∈ E` equal to `1` and every `e ∈ N` different from `1`. -/
def SolvableAlong {G H V : Type} [Group G] [Group H] (ι : G →* H)
    (E N : Set (Monoid.Coprod G (FreeGroup V))) : Prop :=
  ∃ v : V → H, (∀ e ∈ E, Monoid.Coprod.lift ι (FreeGroup.lift v) e = 1) ∧
    ∀ e ∈ N, Monoid.Coprod.lift ι (FreeGroup.lift v) e ≠ 1

/-- `G` is `κ`-existentially closed: every system of fewer than `κ` equations and inequations over
`G` that is solvable in an overgroup of `G` is solvable in `G`. -/
def IsExistentiallyClosed (κ : Cardinal.{0}) (G : Type) [Group G] : Prop :=
  ∀ (V : Type) (E N : Set (Monoid.Coprod G (FreeGroup V))),
    Cardinal.mk E + Cardinal.mk N < κ →
      (∃ (H : Type) (_ : Group H) (ι : G →* H), Function.Injective ι ∧ SolvableAlong ι E N) →
        SolvableAlong (MonoidHom.id G) E N

/-- Kourovka 20.40: if `κ` is a regular cardinal and `G` is a `κ`-existentially closed group of
cardinality `λ > κ`, then `|Aut G| = 2^λ`. -/
def conjecture : Prop :=
  ∀ κ : Cardinal.{0}, κ.IsRegular → ∀ (G : Type) [Group G], IsExistentiallyClosed κ G →
    κ < Cardinal.mk G → Cardinal.mk (MulAut G) = 2 ^ Cardinal.mk G

-- Carried source audit `KOU-20.40` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): No, not necessarily: Corson-Shelah arXiv:2610.39700 (human), new in v50.
Kourovka Notebook v50 (2 Nov 2026), Problem 20.40 marked solved: see note; entry status dated
2026-10-20 cites the v48 (6 Oct) revision. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: The Kourovka Notebook, 21st edition,
arXiv:1401.0300v50 (2 November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka20Problem40`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.Kourovka20Problem40Wanted
