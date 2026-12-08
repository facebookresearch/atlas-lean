/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace CoalitionCounts

/-- Coalitions of the players other than `i` with weight `x` and size `c`. -/
public def coalitionBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x c : ℕ) :
    Finset (Finset (Fin n)) :=
  ((Finset.univ.erase i).powerset).filter (fun S => S.card = c ∧ ∑ j ∈ S, w j = x)

/-- The number of labeled coalitions in the weight-and-size bin `(x, c)`. -/
public def coalitionCount {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (x c : ℕ) : ℕ :=
  (coalitionBin w i x c).card

/-- Coalition counts by size and weight excluding one player. The players `Fin n`
represent the labels `1, …, n`, with natural-number weights, including zero.
The distinguished player `i : Fin n` supplies the nonempty player population.
Every coalition belongs to exactly its own weight-and-size bin; equal weights
preserve distinct players and hence singleton multiplicity. The `(0, 0)` bin contains just
the empty coalition and has count one, a bin has count zero if its size is at least `n` or its
weight exceeds the sum of the weights of the players other than `i`, the total count is
`2 ^ (n - 1)`, and a weight is attainable exactly when a bin at that weight is nonempty. The final
conjunct gives the complete tables for weights `(2, 1, 1)`: excluding the player of weight `2`, the
nonzero counts are `H(0, 0) = 1`, `H(1, 1) = 2` and `H(2, 2) = 1`; excluding either player of weight
`1`, they are `H(0, 0) = H(1, 1) = H(2, 1) = H(3, 2) = 1`.

Sources: Staudacher et al., *Computing power indices for weighted voting games
via dynamic programming*, Operations Research and Decisions 31(2) (2021), §3,
Theorem 2 (p. 129) and proof of Theorem 4 (p. 132),
https://real.mtak.hu/138847/1/157620-20published.pdf;
T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices
of weighted majority games*, Journal of the Operations Research Society of
Japan 43(1) (2000), §2 (p. 72) and §5.2 (pp. 78–79),
https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf. -/
theorem_wanted coalitionCount_spec :
    (∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n),
      (∀ x c : ℕ,
        coalitionCount w i x c =
          (((Finset.univ.erase i).powerset).filter
            (fun S => S.card = c ∧ ∑ j ∈ S, w j = x)).card ∧
        ∀ S : Finset (Fin n),
          S ∈ coalitionBin w i x c ↔
            S ⊆ Finset.univ.erase i ∧ S.card = c ∧ ∑ j ∈ S, w j = x) ∧
      (∀ S ∈ (Finset.univ.erase i).powerset,
        ∃! p : ℕ × ℕ, S ∈ coalitionBin w i p.1 p.2) ∧
      (∀ x : ℕ, coalitionCount w i x 1 =
        ((Finset.univ.erase i).filter (fun j => w j = x)).card) ∧
      coalitionCount w i 0 0 = 1 ∧
      (∀ x c : ℕ, n ≤ c → coalitionCount w i x c = 0) ∧
      (∀ x c : ℕ, (∑ j ∈ Finset.univ.erase i, w j) < x →
        coalitionCount w i x c = 0) ∧
      (∑ x ∈ Finset.range ((∑ j ∈ Finset.univ.erase i, w j) + 1),
        ∑ c ∈ Finset.range n, coalitionCount w i x c) = 2 ^ (n - 1) ∧
      (∀ x : ℕ,
        (∃ S : Finset (Fin n), S ⊆ Finset.univ.erase i ∧ ∑ j ∈ S, w j = x) ↔
          ∃ c : ℕ, 0 < coalitionCount w i x c)) ∧
    (let w : Fin 3 → ℕ := fun j => if j = 0 then 2 else 1
     ∀ x c : ℕ,
       coalitionCount w 0 x c =
         (if x = 0 ∧ c = 0 then 1 else if x = 1 ∧ c = 1 then 2
          else if x = 2 ∧ c = 2 then 1 else 0) ∧
       coalitionCount w 1 x c =
         (if (x = 0 ∧ c = 0) ∨ (x = 1 ∧ c = 1) ∨
             (x = 2 ∧ c = 1) ∨ (x = 3 ∧ c = 2) then 1 else 0) ∧
       coalitionCount w 2 x c = coalitionCount w 1 x c)

end CoalitionCounts
