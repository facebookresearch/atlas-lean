/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CoalitionalGames.CoalitionCounts
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

/-!
# Pivotal coalitions of each size from the coalition counts

In the weighted majority game with natural-number weights `w` on the players `Fin n` and quota
`q`, `pivotalBin w i q c` is the set of coalitions of size `c` for which player `i` is critical
(pivotal), and `pivotalCount w i q c` is its number of elements. For `1 ≤ c`, deleting `i` maps
these coalitions bijectively onto the coalitions of the other players of size `c - 1` whose
weight `x` satisfies `q - wᵢ ≤ x < q`, so `pivotalCount w i q c` is the sum of the coalition
counts `CoalitionCounts.coalitionCount w i x (c - 1)` over those `x`.

## Main results

* `mem_pivotalBin`: membership in `pivotalBin`.
* `image_erase_pivotalBin`: for `1 ≤ c`, the image of `pivotalBin w i q c` under deleting `i`.
* `pivotalCount_eq_sum_coalitionCount`: for `1 ≤ c`, the count as a sum of coalition counts.
* `pivotalCount_spec`: these facts in the source's setting `W / 2 < q ≤ W` and `1 ≤ c ≤ n`,
  with the size profiles of three small games.

The general lemmas need neither `q ≤ W` nor `c ≤ n`. In `pivotalCount_spec`, `W < 2 * q` is
used only through `0 < q`, which makes `w(T) < q` equivalent to `w(T) ≤ q - 1`.

## References

* Staudacher et al., *Computing power indices for weighted voting games via dynamic
  programming*, Operations Research and Decisions 31(2) (2021), §2 and the proof of Theorem 4,
  https://real.mtak.hu/138847/1/157620-20published.pdf.
-/

open scoped BigOperators

namespace PivotalCoalitions

/-- Coalitions of size `c` for which player `i` is critical (pivotal): `i ∈ S`,
`S` is winning and `S.erase i` is losing at quota `q`. -/
@[expose] public def pivotalBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powerset).filter
    (fun S => S.card = c ∧ i ∈ S ∧ q ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S.erase i, w j < q)

/-- The number of coalitions of size `c` for which `i` is critical, `ηᵢ(c)`. -/
@[expose] public def pivotalCount {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) : ℕ :=
  (pivotalBin w i q c).card

/-- Membership in `pivotalBin`: `S` has size `c`, contains `i` and is winning at quota `q`,
and `S.erase i` is losing. This unfolds the critical (swing) player of Staudacher et al.,
*Computing power indices for weighted voting games via dynamic programming*, Operations Research
and Decisions 31(2) (2021), §2 (p. 125), https://real.mtak.hu/138847/1/157620-20published.pdf. -/
@[simp] public theorem mem_pivotalBin {n : ℕ} {w : Fin n → ℕ} {i : Fin n} {q c : ℕ}
    {S : Finset (Fin n)} :
    S ∈ pivotalBin w i q c ↔
      S.card = c ∧ i ∈ S ∧ q ≤ ∑ j ∈ S, w j ∧ ∑ j ∈ S.erase i, w j < q := by
  simp [pivotalBin]

/-- Deleting `i` is injective on the coalitions of size `c` for which `i` is critical. -/
private theorem erase_injOn_pivotalBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q c : ℕ) :
    Set.InjOn (fun S : Finset (Fin n) => S.erase i)
      (pivotalBin w i q c : Set (Finset (Fin n))) := by
  refine (Finset.erase_injOn' i).mono ?_
  intro S hS
  exact (mem_pivotalBin.mp (Finset.mem_coe.mp hS)).2.1

/-- For `1 ≤ c`, deleting `i` maps the coalitions of size `c` for which `i` is critical
onto the coalitions `T ⊆ univ.erase i` of size `c - 1` with `q - wᵢ ≤ w(T) < q`. In the proof of
Theorem 4 (p. 132), Staudacher et al. count the coalitions of size `c` for which `i` is critical
as those in which `i` turns a losing coalition of size `c - 1` into a winning one, for positive
integer weights. The correspondence, for every natural quota and for natural-number weights
including zero, is derived here.

Source: Staudacher et al., *Computing power indices for weighted voting games via dynamic
programming*, Operations Research and Decisions 31(2) (2021), proof of Theorem 4 (p. 132),
https://real.mtak.hu/138847/1/157620-20published.pdf. -/
public theorem image_erase_pivotalBin {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q : ℕ) {c : ℕ}
    (hc : 1 ≤ c) :
    Finset.image (fun S => S.erase i) (pivotalBin w i q c) =
      ((Finset.univ.erase i).powerset).filter
        (fun T => T.card = c - 1 ∧ q - w i ≤ ∑ j ∈ T, w j ∧ ∑ j ∈ T, w j < q) := by
  ext T
  simp only [Finset.mem_image, mem_pivotalBin, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨S, ⟨hcard, hi, hwin, hlose⟩, rfl⟩
    have hsum := Finset.add_sum_erase S w hi
    refine ⟨Finset.erase_subset_erase i (Finset.subset_univ S), ?_, ?_, hlose⟩
    · rw [Finset.card_erase_of_mem hi, hcard]
    · omega
  · rintro ⟨hsub, hcard, hlo, hhi⟩
    have hi : i ∉ T := fun h => by simpa using hsub h
    refine ⟨insert i T, ⟨?_, Finset.mem_insert_self i T, ?_, ?_⟩, Finset.erase_insert hi⟩
    · rw [Finset.card_insert_of_notMem hi, hcard]
      omega
    · rw [Finset.sum_insert hi]
      omega
    · rwa [Finset.erase_insert hi]

/-- For `1 ≤ c`, the number of coalitions of size `c` for which `i` is critical is the sum
of the coalition counts `Hᵢ(x, c - 1)` over `q - wᵢ ≤ x < q`. Staudacher et al. give this sum,
`ηᵢ(v, c) = ∑_{x = q - wᵢ}^{q - 1} C₋ᵢ(n, x, c - 1)`, in the proof of Theorem 4 (p. 132), for
positive integer weights and in their case `q ≤ w(N) - q + 1`. The statement for every natural
quota and for natural-number weights including zero, with `q - wᵢ` truncated at `0`, is derived
here.

Source: Staudacher et al., *Computing power indices for weighted voting games via dynamic
programming*, Operations Research and Decisions 31(2) (2021), proof of Theorem 4 (p. 132),
https://real.mtak.hu/138847/1/157620-20published.pdf. -/
public theorem pivotalCount_eq_sum_coalitionCount {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (q : ℕ)
    {c : ℕ} (hc : 1 ≤ c) :
    pivotalCount w i q c =
      ∑ x ∈ Finset.Ico (q - w i) q, CoalitionCounts.coalitionCount w i x (c - 1) := by
  rw [pivotalCount, ← Finset.card_image_of_injOn (erase_injOn_pivotalBin w i q c),
    image_erase_pivotalBin w i q hc,
    Finset.card_eq_sum_card_fiberwise (f := fun T => ∑ j ∈ T, w j)
      (t := Finset.Ico (q - w i) q)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_Ico] at hx
    unfold CoalitionCounts.coalitionCount CoalitionCounts.coalitionBin
    congr 1
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hsub, hcard, -, -⟩, hx'⟩
      exact ⟨hsub, hcard, hx'⟩
    · rintro ⟨hsub, hcard, hx'⟩
      exact ⟨⟨hsub, hcard, by omega, by omega⟩, hx'⟩
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_filter] at hT
    simpa using And.intro hT.2.2.1 hT.2.2.2

/-- A coalition has at most `n` members, so no coalition of size `c > n` is counted. -/
private theorem pivotalCount_eq_zero_of_lt {n : ℕ} {w : Fin n → ℕ} {i : Fin n} {q c : ℕ}
    (h : n < c) : pivotalCount w i q c = 0 := by
  rw [pivotalCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro S hS
  have h₁ := (mem_pivotalBin.1 hS).1
  have h₂ := Finset.card_le_univ S
  rw [Fintype.card_fin] at h₂
  omega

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
public theorem pivotalCount_spec :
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
      ∀ (c : ℕ) (j : Fin 3), pivotalCount w j 2 c = (if c = 2 then 2 else 0)) := by
  refine ⟨fun n w i => ⟨fun q c S => mem_pivotalBin, fun q hW _ => ⟨fun c hc _ =>
    pivotalCount_eq_sum_coalitionCount w i q hc, fun c hc _ => ⟨?_, fun S₁ h₁ S₂ h₂ h =>
      erase_injOn_pivotalBin w i q c h₁ h₂ h⟩⟩⟩, ?_, ?_, ?_⟩
  · have hq : 0 < q := by omega
    rw [image_erase_pivotalBin w i q hc]
    refine Finset.filter_congr fun T _ => ?_
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, h₂, by omega⟩
  · dsimp only
    intro c
    rcases Nat.lt_or_ge 5 c with h | h
    · simp [pivotalCount_eq_zero_of_lt h, show c ≠ 1 by omega, show c ≠ 2 by omega,
        show c ≠ 3 by omega, show c ≠ 4 by omega]
    · interval_cases c <;> decide
  · dsimp only
    intro c
    rcases Nat.lt_or_ge 3 c with h | h
    · simp [pivotalCount_eq_zero_of_lt h, show c ≠ 2 by omega, show c ≠ 3 by omega]
    · interval_cases c <;> decide
  · dsimp only
    intro c j
    rcases Nat.lt_or_ge 3 c with h | h
    · simp [pivotalCount_eq_zero_of_lt h, show c ≠ 2 by omega]
    · revert j
      interval_cases c <;> decide

end PivotalCoalitions
