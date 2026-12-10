/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-14.22`), CC BY 4.0.
# A Nullstellensatz for irreducible systems over torsion-free linear groups

Kourovka Notebook (Khukhro–Mazurov eds.), Problem 14.22 (G. Baumslag, A. G. Myasnikov,
V. N. Remeslennikov).

A system of equations `S(x₁, …, xₙ) = 1` with coefficients in `G` is a subset `S` of
`G[X] = G * F(X)` (Mathlib's `Monoid.Coprod G (FreeGroup (Fin n))`); a solution is a tuple
`g ∈ Gⁿ` such that every word of `S` evaluates to `1` under the evaluation `G[X] → G` that is the
identity on `G` and sends `xᵢ ↦ gᵢ`. Two systems are *equivalent over `G`* if they have the same
solutions. `Rad_G(T)` is the set of words vanishing on all solutions of `T`, and `√T` is the
smallest normal isolated subgroup of `G[X]` containing `T` (a subgroup `N` is *isolated* if
`wᵏ ∈ N` with `k ≥ 1` implies `w ∈ N`). A system is *irreducible* if its solution set is an
irreducible algebraic set in the Zariski topology: it is nonempty and is not a finite union of
solution sets of systems unless it equals one of them (torsion-free linear groups are equationally
Noetherian, so their Zariski-closed sets are the finite unions of algebraic sets). A group is
*linear* if it embeds in `GL_m(K)` for a field `K`.
-/
module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka14Problem22Wanted

universe u

variable {G : Type u} [Group G] {n : ℕ}

/-- Evaluation of a word of `G[X]` at the tuple `g`: the identity on `G` and `xᵢ ↦ gᵢ`. -/
def eval (g : Fin n → G) : Monoid.Coprod G (FreeGroup (Fin n)) →* G :=
  Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift g)

/-- The solution set `V_G(S) ⊆ Gⁿ` of the system `S`. -/
def solutions (S : Set (Monoid.Coprod G (FreeGroup (Fin n)))) : Set (Fin n → G) :=
  {g | ∀ w ∈ S, eval g w = 1}

/-- `Rad_G(T)`: the words of `G[X]` vanishing at every solution of `T`. -/
def radical (T : Set (Monoid.Coprod G (FreeGroup (Fin n)))) :
    Set (Monoid.Coprod G (FreeGroup (Fin n))) :=
  {w | ∀ g ∈ solutions T, eval g w = 1}

/-- `√T`: the smallest normal isolated subgroup of `G[X]` containing `T`, the intersection of all
normal subgroups `N ⊇ T` such that `wᵏ ∈ N` with `k ≥ 1` implies `w ∈ N`. -/
def isolatedClosure (T : Set (Monoid.Coprod G (FreeGroup (Fin n)))) :
    Subgroup (Monoid.Coprod G (FreeGroup (Fin n))) :=
  sInf {N | N.Normal ∧ (∀ w (k : ℕ), 0 < k → w ^ k ∈ N → w ∈ N) ∧ T ⊆ N}

/-- The system `S` is irreducible: its solution set is nonempty and is not a finite union of
solution sets of systems over `G` unless it equals one of them. -/
def IsIrreducibleSystem (S : Set (Monoid.Coprod G (FreeGroup (Fin n)))) : Prop :=
  (solutions S).Nonempty ∧ ∀ (k : ℕ) (R : Fin k → Set (Monoid.Coprod G (FreeGroup (Fin n)))),
    solutions S = ⋃ i, solutions (R i) → ∃ i, solutions S = solutions (R i)

/-- Kourovka 14.22: for every torsion-free linear group `G`, every irreducible system of equations
over `G` in `n` variables is equivalent over `G` to a finite system `T` with
`Rad_G(T) = √T`. -/
def conjecture : Prop :=
  ∀ (G : Type u) [Group G], (∀ g : G, IsOfFinOrder g → g = 1) →
    (∃ (K : Type u) (_ : Field K) (m : ℕ) (f : G →* GL (Fin m) K), Function.Injective f) →
    ∀ (n : ℕ) (S : Set (Monoid.Coprod G (FreeGroup (Fin n)))), IsIrreducibleSystem S →
      ∃ T : Finset (Monoid.Coprod G (FreeGroup (Fin n))),
        solutions (T : Set (Monoid.Coprod G (FreeGroup (Fin n)))) = solutions S ∧
          radical (T : Set (Monoid.Coprod G (FreeGroup (Fin n)))) =
            (isolatedClosure (T : Set (Monoid.Coprod G (FreeGroup (Fin n)))) :
              Set (Monoid.Coprod G (FreeGroup (Fin n))))

-- Carried source audit `KOU-14.22` (see the Moved/ record).

/--
Claimed not to hold (unrefereed): Not true in general (confirmed by A. G. Myasnikov). Kourovka Notebook v50 (2 Nov
2026), Problem 14.22 marked solved: see note; entry status dated 2026-10-20 cites the v48 (6
Oct) revision. This records external mathematics; no external Lean proof was replayed or
imported by this migration. Source: The Kourovka Notebook, 21st edition, arXiv:1401.0300v50 (2
November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/Kourovka14Problem22`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.Kourovka14Problem22Wanted
