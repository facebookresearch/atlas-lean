/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import CSLibExt.Bioinformatics.RNA.SparseSankoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Statistics of RNA secondary structures

Hofacker, Schuster and Stadler (1998) sum statistics over all secondary structures on `n` points
with minimum hairpin size `m`: non-crossing sets of base pairs `(i, j)` with at least `m` unpaired
points strictly inside each pair, every point in at most one pair (Definition 2.1, Section 2.2
and equation (1)). The structures here are the native ones of
`Cslib.Bioinformatics.RNA.PartitionFunction.structures` on `n` identical points with every pair
allowed (0-based positions; `i + m < j` for each pair), whose number is `watermanNumber m n` by
`card_structures_eq_watermanNumber`. A point is unpaired in a set `P` of pairs when it lies in no
pair of `P` (`Cslib.Bioinformatics.RNA.SparseSankoff.Unpaired`).

The two points of a pair of a structure on `n` points are distinct points below `n`, and distinct
pairs share no point. So for every structure `P` on `n` points, the unpaired points below `n` and
twice the number of pairs of `P` add up to `n` (`card_filter_add_two_mul_card`), and
`unpaired n P = n - 2 |P|` is the number of unpaired points of `P` (`unpaired_eq_card_filter`).
Summing over all structures gives Remark 4.18, `U_n + 2 P_n = n S_n`, for the numbers `U_n` of
unpaired points and `P_n` of base pairs summed over all structures on `n` points. As `S_n` is
positive (`S_pos`), for every real `c`, if `(U_n / S_n) / n → c` then
`(P_n / S_n) / n → (1 - c) / 2` (`tendsto_card_of_tendsto_unpaired`); Theorem 4.17 gives the limit
of `(U_n / S_n) / n`.

## Main definitions

* `structs m n`: the secondary structures on `n` points with minimum hairpin `m`.
* `S m n`: their number `S_n`.
* `total m n f`: the sum `∑_P f(P)` of a statistic `f` over them.
* `unpaired n P`: `n - 2 |P|`, read as `0` when `2 |P| > n`.
* `WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted.alpha m`: the
  smallest positive root `α` of `∑_{k=0}^{m+1} x^k - 4x = 0` (Corollary 4.12), on which the
  asymptotic statements depend; it keeps the namespace of those statements.

## Main results

* `unpaired_eq_card_filter`: for every structure `P` on `n` points with minimum hairpin `m`,
  `unpaired n P` is the number of unpaired points of `P`.
* `total_unpaired_add_two_mul_total_card`: for every minimum hairpin size `m` and every `n`,
  `U_n + 2 P_n = n S_n` (Remark 4.18).

The same paper's asymptotics of `S_n` and of the average numbers of components, external points,
unpaired points and stacks (Corollaries 4.11 and 4.12, Theorems 4.14, 4.16, 4.17 and 4.19) concern
these structures and sums.

## References

* I. L. Hofacker, P. Schuster and P. F. Stadler, "Combinatorics of RNA secondary structures",
  Discrete Applied Mathematics 88 (1998) 207–237, doi:10.1016/S0166-218X(98)00073-0,
  Section 2.1 (Definition 2.1 and unpaired points), Section 2.2, equation (1), Section 3.2 and
  Remark 4.18.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics

open Cslib.Bioinformatics.RNA.PartitionFunction Filter Topology
open Cslib.Bioinformatics.RNA.SparseSankoff (Unpaired)

/-- **RNA secondary structures on `n` points.** The secondary structures on `n` points with
minimum hairpin `m` (every pair allowed).

Source: Hofacker, Schuster and Stadler (1998), Definition 2.1, Section 2.2 (minimum hairpin size
`m ≥ 0`) and equation (1). -/
noncomputable def structs (m n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  structures (fun _ _ : Unit => True) m (List.replicate n ())

/-- **Number of RNA secondary structures.** `S_n`: the number of secondary structures on `n`
points with minimum hairpin `m`.

Source: Hofacker, Schuster and Stadler (1998), equation (1). -/
noncomputable def S (m n : ℕ) : ℝ :=
  (structs m n).card

/-- **Sum of a statistic over RNA secondary structures.** The sum over structures of a statistic
`f`: `∑_{P} f(P)`. The source forms these sums for particular statistics, among them the numbers
`U_n` of unpaired points and `P_n` of base pairs summed over all structures on `n` points.

Source: Hofacker, Schuster and Stadler (1998), Section 3.2 and Remark 4.18. -/
noncomputable def total (m n : ℕ) (f : Finset (ℕ × ℕ) → ℕ) : ℝ :=
  ∑ P ∈ structs m n, (f P : ℝ)

/-- **Unpaired-point statistic of RNA secondary structures.** For a number `n` of points and a
finite set `P` of pairs, `unpaired n P` is `n - 2 |P|`, read as `0` when `2 |P| > n`. In the
source, a point of a secondary structure is unpaired when it lies in no base pair.

Source: Hofacker, Schuster and Stadler (1998), Section 2.1 (unpaired points), Section 3.2 and
Remark 4.18. -/
def unpaired (n : ℕ) (P : Finset (ℕ × ℕ)) : ℕ :=
  n - 2 * P.card

-- The two points of a pair of a structure on `n` points are distinct points below `n`.
private theorem lt_of_mem_structs {m n : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ structs m n) {p : ℕ × ℕ}
    (hp : p ∈ P) : p.1 < p.2 ∧ p.2 < n := by
  have h := (mem_structures _ _ _ _).mp hP
  obtain ⟨_, _, -, hb, -⟩ := h.compl p hp
  have h₂ := (List.getElem?_eq_some_iff.mp hb).1
  have h₁ := h.loop p hp
  simp only [List.length_replicate] at h₂
  omega

-- The points in some pair of a structure `P` on `n` points number `2 |P|`.
private theorem card_biUnion_pair {m n : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ structs m n) :
    (P.biUnion fun p => {p.1, p.2}).card = 2 * P.card := by
  have h := (mem_structures _ _ _ _).mp hP
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun p hp => Finset.card_pair (lt_of_mem_structs hP hp).1.ne,
      Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp q hq hpq
    have := h.disjoint p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    omega

-- For every structure `P` on `n` points, the points below `n` in no pair of `P` and twice the
-- number of pairs of `P` add up to `n`.
theorem card_filter_add_two_mul_card {m n : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ structs m n) :
    ((Finset.range n).filter (Unpaired P)).card + 2 * P.card = n := by
  have hpaired : ((Finset.range n).filter fun i => ¬ Unpaired P i) =
      P.biUnion fun p => {p.1, p.2} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, Unpaired, not_forall, not_and_or, not_not, exists_prop]
    constructor
    · rintro ⟨-, p, hp, h⟩
      exact ⟨p, hp, by omega⟩
    · rintro ⟨p, hp, h⟩
      have := lt_of_mem_structs hP hp
      exact ⟨by omega, p, hp, by omega⟩
  rw [← card_biUnion_pair hP, ← hpaired, Finset.card_filter_add_card_filter_not,
    Finset.card_range]

/-- **Unpaired points of an RNA secondary structure.** For every minimum hairpin size `m`, every
`n` and every secondary structure `P` on `n` points with minimum hairpin `m`, `unpaired n P`, that
is `n - 2 |P|`, is the number of points `i < n` that lie in no pair of `P`: the unpaired points of
`P` in the sense of the source.

Source: Hofacker, Schuster and Stadler (1998), Section 2.1 (Definition 2.1 and unpaired points)
and Section 3.2, whose identity `2 P_n + U_n = n S_n` sums this count over all structures on `n`
points. -/
theorem unpaired_eq_card_filter {m n : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ structs m n) :
    unpaired n P = ((Finset.range n).filter (Unpaired P)).card := by
  have := card_filter_add_two_mul_card hP
  rw [unpaired]
  omega

-- For every structure `P` on `n` points, `unpaired n P + 2 |P| = n`.
theorem unpaired_add_two_mul_card {m n : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ∈ structs m n) :
    unpaired n P + 2 * P.card = n := by
  rw [unpaired_eq_card_filter hP]
  exact card_filter_add_two_mul_card hP

/-- **Unpaired points and base pairs.** For every minimum hairpin size $m$ and every $n$,
$U_n + 2 P_n = n S_n$, where $S_n$ is the number of secondary structures on $n$ points with
minimum hairpin size $m$, and $U_n$ and $P_n$ are the numbers of unpaired points and of base
pairs summed over all those structures.

Source: I. L. Hofacker, P. Schuster and P. F. Stadler, *Combinatorics of RNA Secondary
Structures*, SFI Working Paper 94-04-026, Remark 4.18, p. 16. -/
theorem total_unpaired_add_two_mul_total_card (m n : ℕ) :
    total m n (unpaired n) + 2 * total m n Finset.card = n * S m n := by
  have h : ∀ P ∈ structs m n, (unpaired n P : ℝ) + 2 * (P.card : ℝ) = n := fun P hP => by
    exact_mod_cast unpaired_add_two_mul_card hP
  rw [total, total, S, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl h,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

-- `S_n` is positive: the empty set is a structure on `n` points.
theorem S_pos (m n : ℕ) : 0 < S m n := by
  have h : (∅ : Finset (ℕ × ℕ)) ∈ structs m n :=
    (mem_structures _ _ _ _).mpr ⟨by simp, by simp, by simp, by simp⟩
  rw [S]
  exact_mod_cast Finset.card_pos.mpr ⟨∅, h⟩

-- For every real `c`, if `(U_n / S_n) / n → c` then `(P_n / S_n) / n → (1 - c) / 2`. With the
-- limit `c_U` of `(U_n / S_n) / n` (Theorem 4.17) this gives the limit of base pairs, using
-- `total_unpaired_add_two_mul_total_card`.
theorem tendsto_card_of_tendsto_unpaired (m : ℕ) {c : ℝ}
    (h : Tendsto (fun n : ℕ => total m n (unpaired n) / S m n / n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => total m n Finset.card / S m n / n) atTop (𝓝 ((1 - c) / 2)) := by
  refine ((h.const_sub 1).div_const 2).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hS := (S_pos m n).ne'
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hU : total m n (unpaired n) = n * S m n - 2 * total m n Finset.card := by
    linarith [total_unpaired_add_two_mul_total_card m n]
  rw [hU]
  field_simp
  ring

end Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics

namespace WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted

/-- `α`: the smallest positive root of `∑_{k=0}^{m+1} x^k - 4x = 0` (Corollary 4.12). -/
noncomputable def alpha (m : ℕ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ ∑ k ∈ Finset.range (m + 2), x ^ k - 4 * x = 0}

end WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted
