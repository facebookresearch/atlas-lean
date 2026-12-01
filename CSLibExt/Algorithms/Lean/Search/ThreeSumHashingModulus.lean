/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a hashing modulus with few heavy elements

Chan and He reduce 3SUM to Convolution-3SUM by hashing each of three finite sets of integers
with `x ↦ x mod M` for a modulus `M = p q`, where `p` and `q` are chosen from a finite set `Q`
of primes so that few pairs of elements of one set land in a common bucket. This file proves
that such a choice exists.

For a finite set `S` of integers and a modulus `M`, `collidingPairs S M` is the set of ordered
pairs of distinct elements of `S` that are congruent modulo `M`, and `heavyElements S M` is the
set of elements of `S` congruent modulo `M` to some other element of `S`. The heavy elements are
the first entries of the colliding pairs (`heavyElements_eq_image_fst`), so there are at most as
many heavy elements as colliding pairs (`card_heavyElements_le`).

## Main statements

* `exists_hashing_modulus_few_heavy`: if every difference of two distinct elements of each of
  three sets `S₁`, `S₂`, `S₃` is divisible by at most `Λ` elements of a nonempty finite set
  `Q` of natural numbers, and `18 n Λ² ≤ |Q|²`, then some `p, q ∈ Q` give each of the three
  sets at most `9 Λ² |S|² / |Q|²` colliding pairs and at most `|S|² / (2 n)` heavy elements
  for the modulus `p q`, stated without division.

The proof averages the number of colliding pairs, weighted by `1 / |S|²`, over all pairs
`(p, q) ∈ Q × Q`. An ordered pair of distinct elements whose difference has at most `Λ`
divisors in `Q` collides modulo `p q` for at most `Λ²` such pairs `(p, q)`, since `p q` divides
the difference only if `p` and `q` both do. So some `(p, q)` leaves at most
`3 Λ² |S|² / |Q|²` colliding pairs in each of the three sets, within the stated bound. Choosing
`p` first and then `q`, as Chan and He do, needs fewer candidates; averaging at each of the two
stages gives the constant `9` instead of `3`.

## References

* Timothy M. Chan and Qizheng He, [Reducing 3SUM to Convolution-3SUM]
  (https://people.csail.mit.edu/virgi/6.s078/papers/sosa3sum.pdf), Symposium on Simplicity in
  Algorithms (SOSA), SIAM, 2020, pp. 1–7, Section 5, "Still faster derandomization" (p. 6).
-/

open Finset

namespace Cslib.Algorithms.Lean.ThreeSum

@[expose] public section

/-- **Colliding pairs.** For a finite set $S$ of integers and a natural number $M$, the colliding
pairs of $S$ modulo $M$ are the ordered pairs $(x, y)$ of elements of $S$ with $x \ne y$ and
$x \equiv y \pmod{M}$. Their number is the collision count $\mathrm{coll}(S, M)$. For $M = 0$,
congruence modulo $0$ is equality, so no pair collides. -/
def collidingPairs (S : Finset ℤ) (M : ℕ) : Finset (ℤ × ℤ) :=
  {x ∈ S.offDiag | x.1 ≡ x.2 [ZMOD M]}

/-- **Heavy elements.** For a finite set $S$ of integers and a natural number $M$, an element
$s \in S$ is heavy for $M$ if some element $t \in S$ with $t \ne s$ satisfies
$t \equiv s \pmod{M}$: the heavy elements are those whose residue class modulo $M$ meets $S$ in
at least two elements. For $M = 0$, congruence modulo $0$ is equality, so no element is
heavy. -/
def heavyElements (S : Finset ℤ) (M : ℕ) : Finset ℤ :=
  {s ∈ S | ∃ t ∈ S, t ≠ s ∧ t ≡ s [ZMOD M]}

end

public section

variable {S : Finset ℤ} {M : ℕ}

theorem mem_collidingPairs {x : ℤ × ℤ} :
    x ∈ collidingPairs S M ↔ x.1 ∈ S ∧ x.2 ∈ S ∧ x.1 ≠ x.2 ∧ x.1 ≡ x.2 [ZMOD M] := by
  simp [collidingPairs, and_assoc]

theorem mem_heavyElements {s : ℤ} :
    s ∈ heavyElements S M ↔ s ∈ S ∧ ∃ t ∈ S, t ≠ s ∧ t ≡ s [ZMOD M] := by
  simp [heavyElements]

theorem heavyElements_eq_image_fst :
    heavyElements S M = (collidingPairs S M).image Prod.fst := by
  ext s
  simp only [mem_heavyElements, mem_image, mem_collidingPairs, Prod.exists, exists_and_right,
    exists_eq_right]
  constructor
  · rintro ⟨hs, t, ht, hts, hmod⟩
    exact ⟨t, hs, ht, hts.symm, hmod.symm⟩
  · rintro ⟨t, hs, ht, hst, hmod⟩
    exact ⟨hs, t, ht, hst.symm, hmod.symm⟩

theorem card_heavyElements_le : #(heavyElements S M) ≤ #(collidingPairs S M) := by
  rw [heavyElements_eq_image_fst]
  exact card_image_le

@[simp]
theorem collidingPairs_empty (M : ℕ) : collidingPairs ∅ M = ∅ := by
  simp [collidingPairs]

end

/-! ### The averaging argument -/

-- An ordered pair whose difference has at most `Λ` divisors in `Q` collides modulo `p q` for at
-- most `Λ²` pairs `(p, q) ∈ Q × Q`, since `p q` divides the difference only if `p` and `q` do.
private theorem card_filter_modEq_mul_le {Q : Finset ℕ} {Λ : ℕ} {x : ℤ × ℤ}
    (hx : #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x.1 - x.2} ≤ Λ) :
    #{a ∈ Q ×ˢ Q | x.1 ≡ x.2 [ZMOD ((a.1 * a.2 : ℕ) : ℤ)]} ≤ Λ ^ 2 := by
  set D := {r ∈ Q | ((r : ℕ) : ℤ) ∣ x.1 - x.2}
  have hsub : {a ∈ Q ×ˢ Q | x.1 ≡ x.2 [ZMOD ((a.1 * a.2 : ℕ) : ℤ)]} ⊆ D ×ˢ D := by
    intro a ha
    obtain ⟨ha, hmod⟩ := mem_filter.1 ha
    obtain ⟨hp, hq⟩ := mem_product.1 ha
    have hdvd : (a.1 : ℤ) * a.2 ∣ x.1 - x.2 := by exact_mod_cast hmod.symm.dvd
    exact mem_product.2 ⟨mem_filter.2 ⟨hp, dvd_of_mul_right_dvd hdvd⟩,
      mem_filter.2 ⟨hq, dvd_of_mul_left_dvd hdvd⟩⟩
  calc #{a ∈ Q ×ˢ Q | x.1 ≡ x.2 [ZMOD ((a.1 * a.2 : ℕ) : ℤ)]} ≤ #(D ×ˢ D) := card_le_card hsub
    _ = #D ^ 2 := by rw [card_product, sq]
    _ ≤ Λ ^ 2 := Nat.pow_le_pow_left hx 2

-- Summed over all `(p, q) ∈ Q × Q`, the colliding pairs of `S` modulo `p q` number at most
-- `Λ² |S|²`.
private theorem sum_card_collidingPairs_le {Q : Finset ℕ} {Λ : ℕ} {S : Finset ℤ}
    (hΛ : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x - y} ≤ Λ) :
    ∑ a ∈ Q ×ˢ Q, #(collidingPairs S (a.1 * a.2)) ≤ Λ ^ 2 * #S ^ 2 := by
  have hswap : ∑ a ∈ Q ×ˢ Q, #(collidingPairs S (a.1 * a.2)) =
      ∑ x ∈ S.offDiag, #{a ∈ Q ×ˢ Q | x.1 ≡ x.2 [ZMOD ((a.1 * a.2 : ℕ) : ℤ)]} := by
    simp_rw [collidingPairs, card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [hswap]
  calc ∑ x ∈ S.offDiag, #{a ∈ Q ×ˢ Q | x.1 ≡ x.2 [ZMOD ((a.1 * a.2 : ℕ) : ℤ)]}
      ≤ ∑ _x ∈ S.offDiag, Λ ^ 2 := by
        refine sum_le_sum fun x hx => card_filter_modEq_mul_le ?_
        obtain ⟨h1, h2, hne⟩ := mem_offDiag.1 hx
        exact hΛ x.1 h1 x.2 h2 hne
    _ = Λ ^ 2 * #S.offDiag := by rw [sum_const_nat fun _ _ => rfl, Nat.mul_comm]
    _ ≤ Λ ^ 2 * #S ^ 2 := by
        gcongr
        rw [offDiag_card, sq]
        exact Nat.sub_le _ _

-- For finitely many sets indexed by `ι`, some `(p, q) ∈ Q × Q` leaves every set at most
-- `|ι| Λ² |S|² / |Q|²` colliding pairs modulo `p q`: average `∑ᵢ coll(Sᵢ, p q) / |Sᵢ|²` over
-- `Q × Q`.
private theorem exists_card_collidingPairs_mul_le {ι : Type*} [Fintype ι] (S : ι → Finset ℤ)
    {Q : Finset ℕ} (hQ : Q.Nonempty) {Λ : ℕ}
    (hΛ : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x - y} ≤ Λ) :
    ∃ p ∈ Q, ∃ q ∈ Q, ∀ i,
      #(collidingPairs (S i) (p * q)) * #Q ^ 2 ≤ Fintype.card ι * Λ ^ 2 * #(S i) ^ 2 := by
  have hQpos : (0 : ℚ) < (#Q : ℚ) ^ 2 := by exact_mod_cast pow_pos hQ.card_pos 2
  have hsum : ∑ a ∈ Q ×ˢ Q, ∑ i, (#(collidingPairs (S i) (a.1 * a.2)) : ℚ) / (#(S i) : ℚ) ^ 2 ≤
      ∑ _a ∈ Q ×ˢ Q, (Fintype.card ι : ℚ) * Λ ^ 2 / (#Q : ℚ) ^ 2 := by
    rw [sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, ← sq, mul_div_cancel₀ _ hQpos.ne',
      sum_comm]
    calc ∑ i, ∑ a ∈ Q ×ˢ Q, (#(collidingPairs (S i) (a.1 * a.2)) : ℚ) / (#(S i) : ℚ) ^ 2
        ≤ ∑ _i : ι, (Λ : ℚ) ^ 2 := by
          refine sum_le_sum fun i _ => ?_
          rw [← sum_div]
          rcases (#(S i)).eq_zero_or_pos with h0 | hpos
          · simp [h0]
          · rw [div_le_iff₀ (by exact_mod_cast pow_pos hpos 2)]
            exact_mod_cast sum_card_collidingPairs_le (hΛ i)
      _ = Fintype.card ι * Λ ^ 2 := by simp
  obtain ⟨⟨p, q⟩, hpq, hle⟩ := exists_le_of_sum_le (hQ.product hQ) hsum
  obtain ⟨hp, hq⟩ := mem_product.1 hpq
  refine ⟨p, hp, q, hq, fun i => ?_⟩
  rcases (#(S i)).eq_zero_or_pos with h0 | hpos
  · simp [card_eq_zero.1 h0]
  have hSpos : (0 : ℚ) < (#(S i) : ℚ) ^ 2 := by exact_mod_cast pow_pos hpos 2
  have hterm : (#(collidingPairs (S i) (p * q)) : ℚ) / (#(S i) : ℚ) ^ 2 ≤
      ∑ j, (#(collidingPairs (S j) (p * q)) : ℚ) / (#(S j) : ℚ) ^ 2 :=
    single_le_sum (f := fun j => (#(collidingPairs (S j) (p * q)) : ℚ) / (#(S j) : ℚ) ^ 2)
      (fun j _ => by positivity) (mem_univ i)
  have hi := hterm.trans hle
  rw [div_le_div_iff₀ hSpos hQpos] at hi
  exact_mod_cast hi

/-! ### The modulus -/

public section

/-- **Choosing a hashing modulus with few heavy elements** (Chan and He). Let $Q$ be a nonempty
finite set of natural numbers, let $n$ and $\Lambda$ be natural numbers with
$18 n \Lambda^2 \le |Q|^2$ (that is, $|Q| \ge \sqrt{18 n}\,\Lambda$), and let $S_1$, $S_2$, $S_3$ be
finite sets of integers such that, for each of them, every difference $x - y$ of two distinct
elements $x, y$ of that set is divisible by at most $\Lambda$ elements of $Q$. Then there are
$p, q \in Q$, possibly equal, such that for the modulus $M = pq$ each $S \in \{S_1, S_2, S_3\}$
satisfies $\mathrm{coll}(S, M) \cdot |Q|^2 \le 9 \Lambda^2 |S|^2$ and
$2n \cdot |H(S, M)| \le |S|^2$. Here $\mathrm{coll}(S, M)$ is the number of ordered pairs
$(x, y)$ of elements of $S$ with $x \ne y$ and $x \equiv y \pmod{M}$, and $H(S, M)$ is the set
of elements $s \in S$ congruent modulo $M$ to some element of $S$ other than $s$, the heavy
elements. So $S$ has at most $9 \Lambda^2 |S|^2 / |Q|^2$ colliding pairs and, when $n \ge 1$, at
most $|S|^2 / (2n)$ heavy elements.

In Chan and He's reduction the elements of $Q$ are primes and the three sets have at most $n$
elements each; the statement needs neither assumption. This is the choice of the hashing modulus
$pq$ in the deterministic reduction of T. M. Chan and Q. He, "Reducing 3SUM to
Convolution-3SUM", SOSA 2020, Section 5 (p. 6), with colliding pairs counted directly and with
explicit constants. -/
theorem exists_hashing_modulus_few_heavy {Q : Finset ℕ} (hQ : Q.Nonempty) {n Λ : ℕ}
    (hQΛ : 18 * n * Λ ^ 2 ≤ #Q ^ 2) {S₁ S₂ S₃ : Finset ℤ}
    (hΛ : ∀ S ∈ [S₁, S₂, S₃], ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x - y} ≤ Λ) :
    ∃ p ∈ Q, ∃ q ∈ Q, ∀ S ∈ [S₁, S₂, S₃],
      #(collidingPairs S (p * q)) * #Q ^ 2 ≤ 9 * Λ ^ 2 * #S ^ 2 ∧
        2 * n * #(heavyElements S (p * q)) ≤ #S ^ 2 := by
  obtain ⟨p, hp, q, hq, hle⟩ := exists_card_collidingPairs_mul_le ![S₁, S₂, S₃] hQ (Λ := Λ)
    (fun i => hΛ _ (by fin_cases i <;> simp))
  refine ⟨p, hp, q, hq, fun S hS => ?_⟩
  have h3 : #(collidingPairs S (p * q)) * #Q ^ 2 ≤ 3 * Λ ^ 2 * #S ^ 2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl
    · simpa using hle 0
    · simpa using hle 1
    · simpa using hle 2
  have h9 : #(collidingPairs S (p * q)) * #Q ^ 2 ≤ 9 * Λ ^ 2 * #S ^ 2 :=
    h3.trans (by gcongr; norm_num)
  refine ⟨h9, Nat.le_of_mul_le_mul_right ?_ (pow_pos hQ.card_pos 2)⟩
  calc 2 * n * #(heavyElements S (p * q)) * #Q ^ 2
      ≤ 2 * n * (#(collidingPairs S (p * q)) * #Q ^ 2) := by
        rw [Nat.mul_assoc]
        gcongr
        exact card_heavyElements_le
    _ ≤ 2 * n * (9 * Λ ^ 2 * #S ^ 2) := by gcongr
    _ = 18 * n * Λ ^ 2 * #S ^ 2 := by ring
    _ ≤ #Q ^ 2 * #S ^ 2 := by gcongr
    _ = #S ^ 2 * #Q ^ 2 := Nat.mul_comm _ _

end

end Cslib.Algorithms.Lean.ThreeSum
