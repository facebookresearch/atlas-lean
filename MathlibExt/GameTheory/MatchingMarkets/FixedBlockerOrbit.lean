/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # A deterministic cycle of blocking-pair improvements -/

@[expose] public section
namespace MathlibExt.GameTheory.FixedBlockerOrbit

/-- **Match the first blocking pair in the supplied priority order.** Three proposers
rank receivers $021,012,120$; receivers rank proposers $201,102,210$. Everyone prefers
any partner to being single. A state is a three-digit base-four code, least significant
digit for proposer zero; digit three denotes being single. A willing pair forms if each
prefers the other to its current partner. Their old partners, if any, become single;
if the list contains no willing pair the state does not change.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.2, p. 189, concerns comparisons
between stable matchings. The priority dynamics and partial states are defined here. -/
def step (order : List (Fin 3 × Fin 3)) (m : Fin 64) : Fin 64 :=
  let old := fun i : Fin 3 => (Fin.ofNat 4 (m.val / 4 ^ i.val) : Fin 4)
  let owner := fun j : Fin 3 => if (old 0).val=j.val then (0 : Fin 4) else
    if (old 1).val=j.val then 1 else if (old 2).val=j.val then 2 else 3
  let R : Fin 3 → Fin 4 → ℕ := ![![0, 2, 1, 3],![0, 1, 2, 3],![2, 0, 1, 3]]
  let S : Fin 3 → Fin 4 → ℕ := ![![1, 2, 0, 3],![1, 0, 2, 3],![2, 1, 0, 3]]
  match order.find? (fun (i, j) => decide (R i j.castSucc < R i (old i) ∧
    S j i.castSucc < S j (owner j))) with
  | none => m
  | some (i, j) =>
    let out := fun k : Fin 3 => if k=i then j.val else if (old k).val=j.val then 3 else (old k).val
    Fin.ofNat 64 (out 0 + 4 * out 1 + 16 * out 2)

/-- **Fixed priorities can perpetually bypass the only stable assignment.** At each
step scan $11,10,02,20,21,01,22,12,00$ in that order, the first digit naming the
proposer. Among valid partial assignments the identity is the only state without a
block. Starting with everyone single, five steps reach the state pairing proposers
zero, one and two to receivers two, one and zero. Its successive eight states are
pairwise distinct and the eighth update returns to it. In contrast the legal requests
$11,22,00$ in that order take the empty market to the unique stable assignment.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.2, p. 189, compares stable
outcomes. The priority cycle and the alternative terminating path are proved here. -/
theorem orbit :
    let order : List (Fin 3 × Fin 3) :=
      [(1, 1), (1, 0), (0, 2), (2, 0), (2, 1), (0, 1), (2, 2), (1, 2), (0, 0)]
    let f := step order; let get := fun (m : Fin 64) (i : Fin 3) => m.val / 4 ^ i.val % 4
    let valid := fun m => ∀ i j : Fin 3, i≠j → get m i≠3 → get m i≠get m j
    let cycle : List (Fin 64) := [6, 39, 35, 19, 18, 28, 52, 7]
    (∀ m, valid m ∧ f m=m ↔ m=36) ∧ f (f (f (f (f 63))))=6 ∧
      cycle.Nodup ∧ (∀ m ∈ cycle, valid m ∧ m≠36) ∧ cycle.map f=cycle.tail++[6] ∧
      step [(0, 0)] (step [(2, 2)] (step [(1, 1)] 63))=36 := by
  decide +kernel

end MathlibExt.GameTheory.FixedBlockerOrbit
