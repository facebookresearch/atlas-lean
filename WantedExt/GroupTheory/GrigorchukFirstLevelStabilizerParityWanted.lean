/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Function.Basic
public import MathlibExt.GroupTheory.FiniteStateConjugacyProblem

/-!
# Parity test for the first-level stabilizer in the first Grigorchuk group

This module defines the standard generators `a`, `b`, `c`, `d` of the first Grigorchuk group
`Γ` as permutations of the vertices of the binary rooted tree, the first-level stabilizer `H`
fixing each of `[0]` and `[1]`, and states that a word over `{a, b, c, d}` represents an
element of `H` if and only if it contains an even number of letters `a`.

Source: I. Lysenok, A. Myasnikov and A. Ushakov, *The Conjugacy Problem in the Grigorchuk
Group is polynomial time decidable*, arXiv:0808.2502v1, §2.1, Lemma 2.1(1).
-/

@[expose] public section

open MathlibExt.GroupTheory.FiniteStateConjugacyProblemKourovka16Problem34Wanted

namespace WantedExt.GroupTheory.GrigorchukFirstLevelStabilizerParityWanted

/-- The letter swap on the binary alphabet: `fin2Flip 0 = 1` and `fin2Flip 1 = 0`. -/
def fin2Flip : Fin 2 → Fin 2 := fun i => if i = 0 then 1 else 0

/-- `fin2Flip` applied twice is the identity. -/
theorem fin2Flip_involutive : Function.Involutive fin2Flip :=
  Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

/-- The generator `a` of the first Grigorchuk group, as a map of the vertices of the binary
rooted tree (finite words over `Fin 2`): `grigA [] = []` and `grigA (x :: w) = fin2Flip x :: w`.
It flips the first letter, hence swaps the two subtrees below the root. -/
def grigA : List (Fin 2) → List (Fin 2)
  | [] => []
  | x :: w => fin2Flip x :: w

/-- `grigA` applied twice is the identity. -/
theorem grigA_involutive : Function.Involutive grigA := by
  intro w
  induction w with
  | nil => rfl
  | cons x ws ih =>
    show grigA (grigA (x :: ws)) = x :: ws
    simp only [grigA]
    rw [fin2Flip_involutive x]

mutual
/-- The generator `b = (a, c)`: `grigB [] = []`, and `grigB (x :: w)` fixes the first letter
`x`, acting as `grigA` on the tail after `0` (`x :: grigA w`) and as `grigC` after `1`. -/
def grigB : List (Fin 2) → List (Fin 2)
  | [] => []
  | x :: w => if x = 0 then x :: grigA w else x :: grigC w

/-- The generator `c = (a, d)`: `grigC [] = []`, and `grigC (x :: w)` fixes the first letter
`x`, acting as `grigA` on the tail after `0` and as `grigD` after `1`. -/
def grigC : List (Fin 2) → List (Fin 2)
  | [] => []
  | x :: w => if x = 0 then x :: grigA w else x :: grigD w

/-- The generator `d = (1, b)`: `grigD [] = []`, and `grigD (x :: w)` fixes the first letter
`x`, acting as the identity on the tail after `0` and as `grigB` after `1`. -/
def grigD : List (Fin 2) → List (Fin 2)
  | [] => []
  | x :: w => if x = 0 then x :: w else x :: grigB w
end

/-- Each of `grigB`, `grigC`, `grigD` applied twice is the identity, proved together since
their definitions are mutually recursive. -/
theorem grigBCD_involutive : ∀ w : List (Fin 2),
    grigB (grigB w) = w ∧ grigC (grigC w) = w ∧ grigD (grigD w) = w := by
  intro w
  induction w with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x ws ih =>
    obtain ⟨ihB, ihC, ihD⟩ := ih
    by_cases hx : x = 0
    · simp only [grigB, grigC, grigD, hx, ite_true]
      refine ⟨?_, ?_, trivial⟩
      · rw [grigA_involutive ws]
      · rw [grigA_involutive ws]
    · simp only [grigB, grigC, grigD, hx, ite_false]
      refine ⟨?_, ?_, ?_⟩
      · rw [ihC]
      · rw [ihD]
      · rw [ihB]

/-- `grigB` applied twice is the identity. -/
theorem grigB_involutive : Function.Involutive grigB :=
  fun w => (grigBCD_involutive w).1

/-- `grigC` applied twice is the identity. -/
theorem grigC_involutive : Function.Involutive grigC :=
  fun w => (grigBCD_involutive w).2.1

/-- `grigD` applied twice is the identity. -/
theorem grigD_involutive : Function.Involutive grigD :=
  fun w => (grigBCD_involutive w).2.2

/-- The permutation of the binary rooted tree's vertices with underlying map `grigA`,
well defined since `grigA` is involutive (`grigA_involutive`). -/
def grigPermA : Equiv.Perm (List (Fin 2)) :=
  Function.Involutive.toPerm grigA grigA_involutive

/-- The permutation of the binary rooted tree's vertices with underlying map `grigB`,
well defined since `grigB` is involutive (`grigB_involutive`). -/
def grigPermB : Equiv.Perm (List (Fin 2)) :=
  Function.Involutive.toPerm grigB grigB_involutive

/-- The permutation of the binary rooted tree's vertices with underlying map `grigC`,
well defined since `grigC` is involutive (`grigC_involutive`). -/
def grigPermC : Equiv.Perm (List (Fin 2)) :=
  Function.Involutive.toPerm grigC grigC_involutive

/-- The permutation of the binary rooted tree's vertices with underlying map `grigD`,
well defined since `grigD` is involutive (`grigD_involutive`). -/
def grigPermD : Equiv.Perm (List (Fin 2)) :=
  Function.Involutive.toPerm grigD grigD_involutive

/-- The tree maps of the standard generators of the first Grigorchuk group: `grigAction 0`
is `grigA`, `grigAction 1` is `grigB`, `grigAction 2` is `grigC` and `grigAction 3` is `grigD`. -/
def grigAction : Fin 4 → List (Fin 2) → List (Fin 2)
  | 0 => grigA
  | 1 => grigB
  | 2 => grigC
  | 3 => grigD

/-- The standard generators of the first Grigorchuk group: `grigGen i` is the permutation of
the binary rooted tree's vertices induced by `grigAction i` (`grigGen 0 = grigPermA`,
`grigGen 1 = grigPermB`, `grigGen 2 = grigPermC`, `grigGen 3 = grigPermD`). The underlying
maps satisfy the recursive section formulas defining `a`, `b`, `c`, `d`: `a` swaps the two
subtrees below the root, while `b`, `c`, `d` fix the first letter and act by `(a, c)`,
`(a, d)`, `(1, b)` on the two subtrees. -/
def grigGen : Fin 4 → Equiv.Perm (List (Fin 2))
  | 0 => grigPermA
  | 1 => grigPermB
  | 2 => grigPermC
  | 3 => grigPermD

/-- The first Grigorchuk group `Γ`: the subgroup of permutations of the binary rooted tree's
vertices generated by the four standard generators, `Subgroup.closure (Set.range grigGen)`. -/
def grigGroup : Subgroup (Equiv.Perm (List (Fin 2))) :=
  Subgroup.closure (Set.range grigGen)

/-- The first-level stabilizer `H`: the subgroup of `Γ` fixing each of the two vertices `[0]`
and `[1]`, the intersection of their `MulAction.stabilizer` subgroups. -/
def firstLevelStabilizer : Subgroup grigGroup :=
  MulAction.stabilizer grigGroup [(0 : Fin 2)] ⊓
    MulAction.stabilizer grigGroup [(1 : Fin 2)]

/-- **Parity test for the first-level stabilizer.** A word over the standard generators
`{a, b, c, d}` of the first Grigorchuk group represents an element of the first-level
stabilizer `H` if and only if it contains an even number of letters `a`.

Source: I. Lysenok, A. Myasnikov and A. Ushakov, *The Conjugacy Problem in the Grigorchuk
Group is polynomial time decidable*, arXiv:0808.2502v1, §2.1, Lemma 2.1(1). -/
public theorem_wanted firstLevelStabilizer_mem_iff_even_aCount :
  ∀ w : List (Fin 4 × Bool),
    wordValue grigGen w ∈ firstLevelStabilizer ↔
      Even (w.countP fun p => decide (p.1 = 0))

end WantedExt.GroupTheory.GrigorchukFirstLevelStabilizerParityWanted
