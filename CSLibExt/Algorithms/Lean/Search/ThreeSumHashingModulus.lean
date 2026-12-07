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
with `x ↦ x mod M` for a modulus `M = p q`, where `p` and `q` are primes chosen one after the
other so that few pairs of elements of one set land in a common bucket. This file proves that the
two choices can be made from any nonempty finite set `Q` of natural numbers that satisfies the
conditions below.

For a finite set `S` of integers and a modulus `M`, `collidingPairs S M` is the set of ordered
pairs of distinct elements of `S` that are congruent modulo `M`, and `heavyElements S M` is the
set of elements of `S` congruent modulo `M` to some other element of `S`. The heavy elements are
the first entries of the colliding pairs (`heavyElements_eq_image_fst`), so there are at most as
many heavy elements as colliding pairs (`card_heavyElements_le`).

## Main statements

* `exists_hashing_modulus_two_stage`: suppose that every difference of two distinct elements of
  each of three sets `S₁`, `S₂`, `S₃` is divisible by at most `Λ` elements of a nonempty finite
  set `Q` of natural numbers, and that `18 n Λ² ≤ |Q|²`. Then some `p ∈ Q` leaves each of the
  three sets at most `3 Λ |S|² / |Q|` colliding pairs modulo `p`; and for every such `p`, some
  `q ∈ Q` leaves each of them at most `9 Λ² |S|² / |Q|²` colliding pairs and at most
  `|S|² / (2 n)` heavy elements modulo `p q`. The bounds are stated without division.
* `exists_hashing_modulus_few_heavy`: the resulting pair `p, q ∈ Q`.

Each stage averages over `Q`, weighting the three sets by `1 / |S|²` (`exists_mem_forall_le`).
In the first, an ordered pair of distinct elements is congruent modulo at most `Λ` elements of
`Q`, so the colliding pairs modulo `p`, summed over `p ∈ Q`, number at most `Λ |S|²`. In the
second, `p` is fixed: a pair congruent modulo `p q` is congruent modulo `p` and modulo `q`, so the
colliding pairs modulo `p q`, summed over `q ∈ Q`, number at most `Λ` times those modulo `p`. As
each heavy element is the first entry of a colliding pair, `18 n Λ² ≤ |Q|²` turns the bound on
colliding pairs modulo `p q` into the bound on heavy elements.

## References

* Timothy M. Chan and Qizheng He, *Reducing 3SUM to Convolution-3SUM*, Symposium on Simplicity in
  Algorithms (SOSA), SIAM, 2020, pp. 1–7, <https://doi.org/10.1137/1.9781611976014.1>
  ([open copy](https://people.csail.mit.edu/virgi/6.s078/papers/sosa3sum.pdf)): Lemmas 2.3 and
  2.4 (p. 3), and Section 5, "Still faster derandomization" (p. 6).
-/

open Finset

namespace Cslib.Algorithms.Lean.ThreeSum

@[expose] public section

/-- **Colliding pairs.** For a finite set $S$ of integers and a natural number $M$, the colliding
pairs of $S$ modulo $M$ are the ordered pairs $(x, y)$ of elements of $S$ with $x \ne y$ and
$x \equiv y \pmod{M}$. Their number is the collision count $\mathrm{coll}(S, M)$: the sum, over
$x \in S$, of the number of elements of $S$ other than $x$ in the residue class of $x$ modulo $M$,
which Chan and He's Lemma 2.4 calls the size of the bucket of $x$ for the hash function
$x \mapsto x \bmod M$. For $M = 0$, congruence modulo $0$ is equality, so no pair collides.

Source: T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in
Algorithms (SOSA), 2020, Lemma 2.4 (p. 3). -/
def collidingPairs (S : Finset ℤ) (M : ℕ) : Finset (ℤ × ℤ) :=
  {x ∈ S.offDiag | x.1 ≡ x.2 [ZMOD M]}

/-- **Heavy elements.** For a finite set $S$ of integers and a natural number $M$, an element
$s \in S$ is heavy for $M$ if some element $t \in S$ with $t \ne s$ satisfies
$t \equiv s \pmod{M}$: the heavy elements are those whose residue class modulo $M$ meets $S$ in
at least two elements. For the hash function $x \mapsto x \bmod M$ they are the elements that
Chan and He's Lemma 2.4 calls bad for the threshold $t = 0$, those whose bucket holds some other
element. For $M = 0$, congruence modulo $0$ is equality, so no element is heavy.

Source: T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in
Algorithms (SOSA), 2020, Lemma 2.4 (p. 3). -/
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

-- A pair that collides modulo `p q` collides modulo `p` and modulo `q`.
theorem collidingPairs_mul_subset (p q : ℕ) :
    collidingPairs S (p * q) ⊆ {x ∈ collidingPairs S p | x.1 ≡ x.2 [ZMOD q]} := by
  intro x hx
  obtain ⟨h1, h2, hne, hmod⟩ := mem_collidingPairs.1 hx
  exact mem_filter.2 ⟨mem_collidingPairs.2 ⟨h1, h2, hne,
    hmod.of_dvd (Int.natCast_dvd_natCast.2 (dvd_mul_right p q))⟩,
    hmod.of_dvd (Int.natCast_dvd_natCast.2 (dvd_mul_left q p))⟩

end

/-! ### Averaging -/

-- Summed over `r ∈ Q`, the pairs of `D` congruent modulo `r` number at most `Λ |D|`, when each
-- pair of `D` holds two distinct elements of `S` and so is congruent modulo at most `Λ` of them.
private theorem sum_card_filter_modEq_le {Q : Finset ℕ} {Λ : ℕ} {S : Finset ℤ}
    (hΛ : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x - y} ≤ Λ)
    {D : Finset (ℤ × ℤ)} (hD : D ⊆ S.offDiag) :
    ∑ r ∈ Q, #{x ∈ D | x.1 ≡ x.2 [ZMOD ((r : ℕ) : ℤ)]} ≤ Λ * #D := by
  have hswap : ∑ r ∈ Q, #{x ∈ D | x.1 ≡ x.2 [ZMOD ((r : ℕ) : ℤ)]} =
      ∑ x ∈ D, #{r ∈ Q | x.1 ≡ x.2 [ZMOD ((r : ℕ) : ℤ)]} := by
    simp_rw [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [hswap]
  calc ∑ x ∈ D, #{r ∈ Q | x.1 ≡ x.2 [ZMOD ((r : ℕ) : ℤ)]} ≤ ∑ _x ∈ D, Λ := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨h1, h2, hne⟩ := mem_offDiag.1 (hD hx)
        calc #{r ∈ Q | x.1 ≡ x.2 [ZMOD ((r : ℕ) : ℤ)]}
            = #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x.1 - x.2} := by
              congr 1
              exact filter_congr fun r _ => by rw [Int.modEq_comm, Int.modEq_iff_dvd]
          _ ≤ Λ := hΛ x.1 h1 x.2 h2 hne
    _ = Λ * #D := by rw [sum_const_nat fun _ _ => rfl, Nat.mul_comm]

-- First stage: summed over `p ∈ Q`, the colliding pairs of `S` modulo `p` number at most `Λ |S|²`.
private theorem sum_card_collidingPairs_le {Q : Finset ℕ} {Λ : ℕ} {S : Finset ℤ}
    (hΛ : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x - y} ≤ Λ) :
    ∑ p ∈ Q, #(collidingPairs S p) ≤ Λ * #S ^ 2 :=
  calc ∑ p ∈ Q, #(collidingPairs S p) ≤ Λ * #S.offDiag :=
        sum_card_filter_modEq_le hΛ subset_rfl
    _ ≤ Λ * #S ^ 2 := by
        gcongr
        rw [offDiag_card, sq]
        exact Nat.sub_le _ _

-- Second stage, for a fixed `p`: summed over `q ∈ Q`, the colliding pairs of `S` modulo `p q`
-- number at most `Λ` times those modulo `p`.
private theorem sum_card_collidingPairs_mul_le {Q : Finset ℕ} {Λ : ℕ} {S : Finset ℤ}
    (hΛ : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x - y} ≤ Λ) (p : ℕ) :
    ∑ q ∈ Q, #(collidingPairs S (p * q)) ≤ Λ * #(collidingPairs S p) :=
  calc ∑ q ∈ Q, #(collidingPairs S (p * q))
      ≤ ∑ q ∈ Q, #{x ∈ collidingPairs S p | x.1 ≡ x.2 [ZMOD ((q : ℕ) : ℤ)]} :=
        sum_le_sum fun q _ => card_le_card (collidingPairs_mul_subset p q)
    _ ≤ Λ * #(collidingPairs S p) := sum_card_filter_modEq_le hΛ (filter_subset _ _)

-- Averaging over a nonempty finite set `T`: if, for each of finitely many indices `i`, the counts
-- `c i a` summed over `a ∈ T` are at most `K w i`, then some `a ∈ T` has `c i a |T|` at most
-- `|ι| K w i` for every `i`. Average `∑ᵢ c i a / w i` over `T`.
private theorem exists_mem_forall_le {α ι : Type*} [Fintype ι] {T : Finset α} (hT : T.Nonempty)
    (c : ι → α → ℕ) (w : ι → ℕ) (K : ℕ) (hsum : ∀ i, ∑ a ∈ T, c i a ≤ K * w i) :
    ∃ a ∈ T, ∀ i, c i a * #T ≤ Fintype.card ι * K * w i := by
  have hTpos : (0 : ℚ) < #T := by exact_mod_cast hT.card_pos
  have havg : ∑ a ∈ T, ∑ i, (c i a : ℚ) / w i ≤
      ∑ _a ∈ T, (Fintype.card ι : ℚ) * K / #T := by
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hTpos.ne', sum_comm]
    calc ∑ i, ∑ a ∈ T, (c i a : ℚ) / w i ≤ ∑ _i : ι, (K : ℚ) := by
          refine sum_le_sum fun i _ => ?_
          rw [← sum_div]
          rcases (w i).eq_zero_or_pos with h0 | hpos
          · simp [h0]
          · rw [div_le_iff₀ (by exact_mod_cast hpos)]
            exact_mod_cast hsum i
      _ = Fintype.card ι * K := by simp
  obtain ⟨a, ha, hle⟩ := exists_le_of_sum_le hT havg
  refine ⟨a, ha, fun i => ?_⟩
  rcases (w i).eq_zero_or_pos with h0 | hpos
  · have hc : c i a ≤ K * w i := (single_le_sum (fun _ _ => Nat.zero_le _) ha).trans (hsum i)
    rw [h0, mul_zero, Nat.le_zero] at hc
    simp [hc]
  have hwpos : (0 : ℚ) < w i := by exact_mod_cast hpos
  have hterm : (c i a : ℚ) / w i ≤ ∑ j, (c j a : ℚ) / w j :=
    single_le_sum (f := fun j => (c j a : ℚ) / w j) (fun j _ => by positivity) (mem_univ i)
  have hi := hterm.trans hle
  rw [div_le_div_iff₀ hwpos hTpos] at hi
  exact_mod_cast hi

-- A property of each of three sets, as a property of each entry of `![S₁, S₂, S₃]`.
private theorem forall_mem_three {P : Finset ℤ → Prop} {S₁ S₂ S₃ : Finset ℤ} :
    (∀ S ∈ [S₁, S₂, S₃], P S) ↔ ∀ i, P (![S₁, S₂, S₃] i) := by
  constructor
  · intro h i
    fin_cases i <;> simp_all
  · intro h S hS
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl
    exacts [h 0, h 1, h 2]

/-! ### The modulus -/

public section

/-- **Choosing a hashing modulus with few heavy elements** (Chan and He). Let $Q$ be a nonempty
finite set of natural numbers, let $n$ and $\Lambda$ be natural numbers with
$18 n \Lambda^2 \le |Q|^2$ (that is, $|Q| \ge \sqrt{18 n}\,\Lambda$), and let $S_1$, $S_2$, $S_3$ be
finite sets of integers such that, for each of them, every difference $x - y$ of two distinct
elements $x, y$ of that set is divisible by at most $\Lambda$ elements of $Q$. For a modulus $M$,
write $\mathrm{coll}(S, M)$ for the number of ordered pairs $(x, y)$ of elements of $S$ with
$x \ne y$ and $x \equiv y \pmod{M}$, and $H(S, M)$ for the set of heavy elements of $S$ for $M$,
the elements $s \in S$ congruent modulo $M$ to some element of $S$ other than $s$. Then the
modulus $M = pq$ can be chosen in two stages:

1. some $p \in Q$ satisfies $\mathrm{coll}(S, p) \cdot |Q| \le 3 \Lambda |S|^2$ for each
   $S \in \{S_1, S_2, S_3\}$;
2. for every $p \in Q$ with this property, some $q \in Q$, possibly equal to $p$, satisfies
   $\mathrm{coll}(S, pq) \cdot |Q|^2 \le 9 \Lambda^2 |S|^2$ and $2n \cdot |H(S, pq)| \le |S|^2$
   for each $S \in \{S_1, S_2, S_3\}$.

So a search through $Q$ for such a $p$, followed by a search through $Q$ for a $q$ that completes
it, finds $p, q \in Q$ for which each of the three sets $S$ has at most
$9 \Lambda^2 |S|^2 / |Q|^2$ colliding pairs and, when $n \ge 1$, at most $|S|^2 / (2n)$ heavy
elements modulo $pq$.

Chan and He draw $p$ and $q$ from the primes in a range, and their sets have at most $n$
elements; the statement needs neither restriction. It is their two-stage choice of the hashing
modulus in the deterministic reduction of 3SUM to Convolution-3SUM, with colliding pairs counted
directly and with explicit constants.

Source: T. M. Chan and Q. He, "Reducing 3SUM to Convolution-3SUM", Symposium on Simplicity in
Algorithms (SOSA), 2020, Section 5, "Still faster derandomization" (p. 6). -/
theorem exists_hashing_modulus_two_stage {Q : Finset ℕ} (hQ : Q.Nonempty) {n Λ : ℕ}
    (hQΛ : 18 * n * Λ ^ 2 ≤ #Q ^ 2) {S₁ S₂ S₃ : Finset ℤ}
    (hΛ : ∀ S ∈ [S₁, S₂, S₃], ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x - y} ≤ Λ) :
    (∃ p ∈ Q, ∀ S ∈ [S₁, S₂, S₃], #(collidingPairs S p) * #Q ≤ 3 * Λ * #S ^ 2) ∧
      ∀ p ∈ Q, (∀ S ∈ [S₁, S₂, S₃], #(collidingPairs S p) * #Q ≤ 3 * Λ * #S ^ 2) →
        ∃ q ∈ Q, ∀ S ∈ [S₁, S₂, S₃],
          #(collidingPairs S (p * q)) * #Q ^ 2 ≤ 9 * Λ ^ 2 * #S ^ 2 ∧
            2 * n * #(heavyElements S (p * q)) ≤ #S ^ 2 := by
  have hΛ' := forall_mem_three.1 hΛ
  refine ⟨?_, fun p _ hp => ?_⟩
  · -- First stage: average the colliding pairs modulo `p` over `p ∈ Q`.
    obtain ⟨p, hpQ, hle⟩ := exists_mem_forall_le hQ
      (fun i p => #(collidingPairs (![S₁, S₂, S₃] i) p)) (fun i => #(![S₁, S₂, S₃] i) ^ 2) Λ
      fun i => sum_card_collidingPairs_le (hΛ' i)
    refine ⟨p, hpQ, forall_mem_three.2 fun i => ?_⟩
    simpa [Nat.mul_assoc] using hle i
  · -- Second stage: for this `p`, average the colliding pairs modulo `p q` over `q ∈ Q`.
    have hp' := forall_mem_three.1 hp
    obtain ⟨q, hqQ, hle⟩ := exists_mem_forall_le hQ
      (fun i q => #(collidingPairs (![S₁, S₂, S₃] i) (p * q)) * #Q)
      (fun i => #(![S₁, S₂, S₃] i) ^ 2) (3 * Λ ^ 2) fun i => by
        rw [← sum_mul]
        calc (∑ q ∈ Q, #(collidingPairs (![S₁, S₂, S₃] i) (p * q))) * #Q
            ≤ Λ * #(collidingPairs (![S₁, S₂, S₃] i) p) * #Q := by
              gcongr
              exact sum_card_collidingPairs_mul_le (hΛ' i) p
          _ = Λ * (#(collidingPairs (![S₁, S₂, S₃] i) p) * #Q) := Nat.mul_assoc _ _ _
          _ ≤ Λ * (3 * Λ * #(![S₁, S₂, S₃] i) ^ 2) := Nat.mul_le_mul_left Λ (hp' i)
          _ = 3 * Λ ^ 2 * #(![S₁, S₂, S₃] i) ^ 2 := by ring
    refine ⟨q, hqQ, forall_mem_three.2 fun i => ?_⟩
    have h9 : #(collidingPairs (![S₁, S₂, S₃] i) (p * q)) * #Q ^ 2 ≤
        9 * Λ ^ 2 * #(![S₁, S₂, S₃] i) ^ 2 := by
      have := hle i
      simp only [Fintype.card_fin] at this
      calc #(collidingPairs (![S₁, S₂, S₃] i) (p * q)) * #Q ^ 2
          = #(collidingPairs (![S₁, S₂, S₃] i) (p * q)) * #Q * #Q := by ring
        _ ≤ 3 * (3 * Λ ^ 2) * #(![S₁, S₂, S₃] i) ^ 2 := this
        _ = 9 * Λ ^ 2 * #(![S₁, S₂, S₃] i) ^ 2 := by ring
    refine ⟨h9, Nat.le_of_mul_le_mul_right ?_ (pow_pos hQ.card_pos 2)⟩
    calc 2 * n * #(heavyElements (![S₁, S₂, S₃] i) (p * q)) * #Q ^ 2
        ≤ 2 * n * (#(collidingPairs (![S₁, S₂, S₃] i) (p * q)) * #Q ^ 2) := by
          rw [Nat.mul_assoc]
          gcongr
          exact card_heavyElements_le
      _ ≤ 2 * n * (9 * Λ ^ 2 * #(![S₁, S₂, S₃] i) ^ 2) := by gcongr
      _ = 18 * n * Λ ^ 2 * #(![S₁, S₂, S₃] i) ^ 2 := by ring
      _ ≤ #Q ^ 2 * #(![S₁, S₂, S₃] i) ^ 2 := by gcongr
      _ = #(![S₁, S₂, S₃] i) ^ 2 * #Q ^ 2 := Nat.mul_comm _ _

-- The pair of moduli that the two stages give, stated on its own.
theorem exists_hashing_modulus_few_heavy {Q : Finset ℕ} (hQ : Q.Nonempty) {n Λ : ℕ}
    (hQΛ : 18 * n * Λ ^ 2 ≤ #Q ^ 2) {S₁ S₂ S₃ : Finset ℤ}
    (hΛ : ∀ S ∈ [S₁, S₂, S₃], ∀ x ∈ S, ∀ y ∈ S, x ≠ y → #{r ∈ Q | ((r : ℕ) : ℤ) ∣ x - y} ≤ Λ) :
    ∃ p ∈ Q, ∃ q ∈ Q, ∀ S ∈ [S₁, S₂, S₃],
      #(collidingPairs S (p * q)) * #Q ^ 2 ≤ 9 * Λ ^ 2 * #S ^ 2 ∧
        2 * n * #(heavyElements S (p * q)) ≤ #S ^ 2 := by
  obtain ⟨⟨p, hp, hfirst⟩, hsecond⟩ := exists_hashing_modulus_two_stage hQ hQΛ hΛ
  obtain ⟨q, hq, hbounds⟩ := hsecond p hp hfirst
  exact ⟨p, hp, q, hq, hbounds⟩

end

end Cslib.Algorithms.Lean.ThreeSum
