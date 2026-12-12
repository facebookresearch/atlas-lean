/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.CoalitionalGames.CoalitionCounts
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Defs

open scoped BigOperators

namespace PivotalCoalitions

/-- Coalitions of size `c` for which player `i` is critical (pivotal): `i ∈ S`,
`S` is winning and `S.erase i` is losing at quota `q`. -/
public def pivotalBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powerset).filter
    (fun S => S.card = c ∧ i ∈ S ∧ q ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S.erase i, w j < q)

/-- The number of coalitions of size `c` for which `i` is critical, `ηᵢ(c)`. -/
public def pivotalCount {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) : ℕ :=
  (pivotalBin w i q c).card

/-- Pivotal coalitions of each size from the coalition counts. The players `Fin n`
represent the labels `1, …, n`, with natural-number weights, including zero; the
distinguished player `i : Fin n` supplies the nonempty player population. At integer
quota `q` with `W / 2 < q ≤ W`, stated as `(∑ j, w j) < 2 * q ∧ q ≤ ∑ j, w j`, a
coalition `S` is winning when `q ≤ w(S)` and losing otherwise; player `i` is critical
(pivotal) for `S` when `i ∈ S`, `S` is winning and `S.erase i` is losing. For `1 ≤ c ≤ n`
the number `ηᵢ(c)` of coalitions of size `c` for which `i` is critical is the sum of the
coalition counts `Hᵢ(x, c - 1)` over `max(0, q - wᵢ) ≤ x ≤ q - 1`, since `S ↦ S.erase i`
is a bijection from those coalitions onto the coalitions `T ⊆ univ.erase i` of size `c - 1`
with `q - wᵢ ≤ w(T) ≤ q - 1`; only entries with `x ≤ q - 1` occur. The final conjuncts give
`η(c)` for `c = 1, …, n`: in `[6; 4, 3, 1, 1, 1]` the vectors `(0, 1, 6, 4, 0)`, `(0, 1, 3, 1, 0)`
and `(0, 0, 2, 1, 0)` for the players of weights `4`, `3` and `1`; in `[3; 2, 1, 1]` the vectors
`(0, 2, 1)` and `(0, 1, 0)`; in `[2; 1, 1, 1]` the vector `(0, 2, 0)` for every player.

Source: Staudacher et al., *Computing power indices for weighted voting games via dynamic
programming*, Operations Research and Decisions 31(2) (2021), §2, Definition 1 (p. 125),
Example 1 (pp. 127–128), and the proof of Theorem 4 (p. 132),
https://real.mtak.hu/138847/1/157620-20published.pdf. The proof gives the size-by-weight
sum for positive integer weights; it does not prove the extension to zero weights. Example 1
gives the five-player game and its critical coalitions. The three size profiles for that game
and the profiles for the two three-player games are evaluations, not tables quoted here.

Source: T. Matsui and Y. Matsui, *A survey of algorithms for calculating power indices of
weighted majority games*, Journal of the Operations Research Society of Japan 43(1) (2000),
§§2–3.1 (pp. 72–73), https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.43_01_071.pdf,
for the quota and nonnegative-integer-weight conventions. -/
theorem_wanted pivotalCount_spec :
    (∀ (n : ℕ) (w : Fin n → ℕ) (i : Fin n),
      (∀ (q c : ℕ) (S : Finset (Fin n)),
        S ∈ pivotalBin w i q c ↔
          S.card = c ∧ i ∈ S ∧ q ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S.erase i, w j < q) ∧
      (∀ (q : ℕ), (∑ j, w j) < 2 * q → q ≤ ∑ j, w j →
        (∀ c : ℕ, 1 ≤ c → c ≤ n →
          pivotalCount w i q c =
            ∑ x ∈ Finset.Ico (q - w i) q,
              CoalitionCounts.coalitionCount w i x (c - 1)) ∧
        ∀ c : ℕ, 1 ≤ c → c ≤ n →
          Finset.image (fun S => S.erase i) (pivotalBin w i q c) =
              ((Finset.univ.erase i).powerset).filter
                (fun T => T.card = c - 1 ∧ q - w i ≤ ∑ j ∈ T, w j ∧
                  ∑ j ∈ T, w j ≤ q - 1) ∧
            ∀ S₁ ∈ pivotalBin w i q c, ∀ S₂ ∈ pivotalBin w i q c,
              S₁.erase i = S₂.erase i → S₁ = S₂)) ∧
    (let w : Fin 5 → ℕ := fun j => if j = 0 then 4 else if j = 1 then 3 else 1
      ∀ c : ℕ,
        pivotalCount w 0 6 c =
          (if c = 1 then 0 else if c = 2 then 1 else if c = 3 then 6
            else if c = 4 then 4 else 0) ∧
        pivotalCount w 1 6 c =
          (if c = 1 then 0 else if c = 2 then 1 else if c = 3 then 3
            else if c = 4 then 1 else 0) ∧
        pivotalCount w 2 6 c = (if c = 3 then 2 else if c = 4 then 1 else 0) ∧
        pivotalCount w 3 6 c = pivotalCount w 2 6 c ∧
        pivotalCount w 4 6 c = pivotalCount w 2 6 c) ∧
    (let w : Fin 3 → ℕ := fun j => if j = 0 then 2 else 1
      ∀ c : ℕ,
        pivotalCount w 0 3 c = (if c = 2 then 2 else if c = 3 then 1 else 0) ∧
        pivotalCount w 1 3 c = (if c = 2 then 1 else 0) ∧
        pivotalCount w 2 3 c = pivotalCount w 1 3 c) ∧
    (let w : Fin 3 → ℕ := fun _ => 1
      ∀ (c : ℕ) (j : Fin 3), pivotalCount w j 2 c = (if c = 2 then 2 else 0))

end PivotalCoalitions
