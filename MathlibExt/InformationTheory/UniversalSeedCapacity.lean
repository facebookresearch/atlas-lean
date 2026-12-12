/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capacity and equality for a finite universal hash family

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, footnote 2, p. 179; §6.4, Problem 6.3(3), pp. 203–204. Vadhan notes an asymptotic
randomness requirement for universal families and asks for the collision–distance correspondence.
The finite shortening bound and saturation conditions are proved here for collision universality,
not assumed pairwise independence.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.UniversalSeedCapacity

open Finset

variable {X S Y : Type*} [Fintype X] [Fintype S] [Fintype Y] [DecidableEq Y]

/-- **Collision columns of two keys.** Count the seed labels where the two table entries are
equal. With a uniform nonempty seed space the collision probability is this count divided by
the number of seeds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.3(3), pp. 203–204, asks how collision relates to relative distance. Here the agreement
count includes each seed label with its multiplicity. -/
def agreements (table : S → X → Y) (x z : X) : ℕ := #{s | table s x = table s z}

/-- **Universal hash condition.** For distinct keys, at most a $1/M$ fraction of the nonempty
seed space yields a collision, with $M$ the positive output alphabet size. The integer form
requires neither divisibility nor pairwise independent outputs.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.3, pp. 203–204, defines the collision bound; this is its zero-slack specialization for
labeled finite families. -/
def Universal (table : S → X → Y) : Prop :=
  ∀ x z, x ≠ z → Fintype.card Y * agreements table x z ≤ Fintype.card S

/-- **A bucket at one seed.** Select all keys producing the given symbol at that seed. This is
shortening at a fixed coordinate, not deletion of an arbitrary coordinate from every codeword.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.3(3), p. 204, associates one code coordinate to each hash. The shortened bucket and its
optimal cardinality are analyzed here. -/
def bucket (table : S → X → Y) (s : S) (y : Y) : Finset X := univ.filter (table s · = y)

private def hist (B : Finset X) (f : X → Y) (y : Y) := (B.filter fun x ↦ f x = y).card

omit [Fintype X] in
private lemma counts (B : Finset X) (f : X → Y) : ∑ y, hist B f y = B.card := by
  simpa [hist] using sum_card_fiberwise_eq_card_filter B univ f

omit [Fintype X] in
private lemma pairs (B : Finset X) (table : S → X → Y) :
    (∑ x ∈ B, ∑ z ∈ B, agreements table x z) = ∑ s, ∑ y, hist B (table s) y ^ 2 := by
  have per (s : S) : (∑ x ∈ B, ∑ z ∈ B, if table s x = table s z then 1 else 0) =
      ∑ y, hist B (table s) y ^ 2 := by
    calc
      _ = ∑ x ∈ B, hist B (table s) (table s x) := sum_congr rfl fun x _ ↦ by simp [hist, eq_comm]
      _ = _ := by
        rw [← sum_fiberwise' B (table s) (hist B (table s))]
        simp [hist, sq]
  simp only [agreements, card_eq_sum_ones, sum_filter]
  rw [sum_comm]; simp_rw [sum_comm (s := B) (t := univ)]; rw [sum_comm]
  rw [sum_comm (s := B) (t := univ)]
  apply sum_congr rfl; intro s _; rw [sum_comm (s := B) (t := B)]; exact per s

omit [Fintype X] in
private lemma col_defect (B : Finset X) (f : X → Y) (hm : 0 < Fintype.card Y) :
    let M : ℝ := Fintype.card Y
    let b : ℝ := B.card
    let n y : ℝ := hist B f y
    let slack := M*(∑ y, n y ^ 2) - b^2
    0 ≤ slack ∧ (slack = 0 ↔ ∀ y, M*n y = b) := by
  intro M b n slack
  have H : ∑ y, (M*n y - b)^2 = M*slack := by
    have hn : ∑ y, n y = b := by dsimp only [n,b]; exact_mod_cast counts B f
    simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← sum_mul, mul_assoc, ← mul_sum,
      hn, sum_const, card_univ, nsmul_eq_mul]; change _ + M * b ^ 2 = _; dsimp only [slack]; ring
  have hM : 0 < M := Nat.cast_pos.mpr hm
  have nn := sum_nonneg (s := univ) fun y _ ↦ sq_nonneg (M*n y-b)
  refine ⟨nonneg_of_mul_nonneg_right (H ▸ nn) hM, ?_, ?_⟩
  · intro hz y; rw [hz, mul_zero] at H
    have h := (sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (M*n j-b)).mp H y (mem_univ _)
    nlinarith
  · intro he; simp_rw [he, sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hM.ne'

/-- **Shortening bound and equality inside one bucket.** In a universal family with $M\ge2$
outputs and $D$ seed labels, a fixed seed and output define a bucket of at most $D$ keys.
If the bucket has size $D$, each distinct pair in it agrees on exactly $D/M$ seed labels
(including the fixed one), and every other seed distributes its keys evenly over all $M$ outputs.
The equalities below are exact integer products, not floors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
footnote 2 on p. 179 mentions nonpositive inner products; Problem 6.3(3), p. 204, asks about code
distance. This shortened count and equality case are proved here. -/
theorem shortening (table : S → X → Y) (hu : Universal table) (hM : 2 ≤ Fintype.card Y)
    (s₀ : S) (y₀ : Y) :
    let B := bucket table s₀ y₀
    B.card ≤ Fintype.card S ∧ (B.card = Fintype.card S →
      (∀ x ∈ B, ∀ z ∈ B, x ≠ z → Fintype.card Y * agreements table x z = Fintype.card S) ∧
      ∀ s, s ≠ s₀ → ∀ y, Fintype.card Y * (B.filter (table s · = y)).card = Fintype.card S) := by
  classical
  intro B
  let M : ℝ := Fintype.card Y
  let D : ℝ := Fintype.card S
  let b : ℝ := B.card
  let gap x z := (if x = z then M*D else D) - M * agreements table x z
  let dev s := M * (∑ y, (hist B (table s) y : ℝ)^2) - b^2
  have hg x z : 0 ≤ gap x z := by
    dsimp [gap]; split_ifs with he
    · subst z; simp [agreements, D]
    · apply sub_nonneg.mpr; dsimp only [M,D]; exact_mod_cast hu x z he
  have hd s := col_defect B (table s) (by omega : 0 < Fintype.card Y)
  have hd0 s : 0 ≤ dev s := (hd s).1
  have base : dev s₀ = (M-1)*b^2 := by
    have cnt y : hist B (table s₀) y = if y = y₀ then B.card else 0 := by
      have he : B.filter (table s₀ · = y) = if y = y₀ then B else ∅ := by
        ext x; by_cases hy : y = y₀ <;> simp [B,bucket,hy]; grind
      rw [hist,he]; split_ifs <;> simp
    dsimp only [dev]; simp only [cnt]; push_cast; simp [b,ite_pow]; ring
  have allPairs : (∑ x ∈ B, ∑ z ∈ B, (agreements table x z : ℝ)) =
      ∑ s, ∑ y, (hist B (table s) y : ℝ)^2 := by exact_mod_cast pairs B table
  have per x (hx : x ∈ B) : (∑ z ∈ B, if x = z then M*D else D) = (M-1)*D + b*D := by
    have he z : (if x = z then M*D else D) = (if x = z then (M-1)*D else 0) + D := by
      split_ifs <;> ring
    simp_rw [he]; simp [sum_add_distrib, sum_ite_eq, hx, b]
  let G := ∑ x ∈ B, ∑ z ∈ B, gap x z
  let V := ∑ s ∈ univ.erase s₀, dev s
  have identity : G + V = (M-1)*b*(D-b) := by
    have H : G = b*((M-1)*D + b*D) - M * (∑ s, ∑ y, (hist B (table s) y : ℝ)^2) := by
      dsimp only [G,gap]; simp only [sum_sub_distrib, ← mul_sum, allPairs]
      rw [sum_congr rfl (fun x hx ↦ per x hx)]; simp [b]
    have H' : V + dev s₀ = M * (∑ s, ∑ y, (hist B (table s) y : ℝ)^2) - D*b^2 := by
      rw [show V + dev s₀ = ∑ s, dev s from sum_erase_add univ dev (mem_univ s₀)]
      simp [dev, sum_sub_distrib, ← mul_sum, D]
    rw [base] at H'; linarith only [H,H']
  have g0 : 0 ≤ G := sum_nonneg fun x _ ↦ sum_nonneg fun z _ ↦ hg x z
  have v0 : 0 ≤ V := sum_nonneg fun s _ ↦ hd0 s
  have mpos : 0 < M-1 := sub_pos.mpr (by dsimp only [M]; exact_mod_cast hM)
  have bd : b ≤ D := by
    by_contra! hb; have hd' : 0 ≤ D := Nat.cast_nonneg _
    nlinarith [mul_neg_of_pos_of_neg (mul_pos mpos (by linarith : 0 < b)) (sub_neg.mpr hb)]
  refine ⟨by dsimp only [b,D] at bd; exact_mod_cast bd, ?_⟩
  intro full; have beq : b = D := by dsimp only [b,D]; exact_mod_cast full
  rw [beq, sub_self, mul_zero] at identity
  have hgz := (sum_eq_zero_iff_of_nonneg fun x _ ↦ sum_nonneg fun z _ ↦ hg x z).mp
    (by linarith : G = 0)
  have hvz := (sum_eq_zero_iff_of_nonneg fun s _ ↦ hd0 s).mp (by linarith : V = 0)
  constructor
  · intro x hx z hz hne; have h := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hg x j).mp (hgz x hx) z hz
    simp only [gap, ite_eq_right hne, sub_eq_zero, M, D] at h; exact_mod_cast h.symm
  · intro s hne y; have h := (hd s).2.mp (hvz s (mem_erase.mpr ⟨hne,mem_univ _⟩)) y
    have H := h.trans beq; dsimp only [D, hist] at H; exact_mod_cast H

omit [Fintype S] in
private lemma bucket_sum (table : S → X → Y) (s : S) :
    ∑ y, (bucket table s y).card = Fintype.card X :=
  (counts univ (table s)).trans card_univ

/-- **Capacity and saturation at every seed.** For a finite universal table with nonempty seed
space and at least two output symbols, $N\le MD$. Equality is equivalent, for any fixed seed,
to every one of its $M$ buckets containing exactly $D$ keys. Hence equality at a single seed
already forces this balance at every seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
p. 179, footnote 2, discusses a lower bound on random bits. The sharp cardinality inequality and
bucket characterization here come from shortening, not a stated constant in that footnote or the
correspondence asked for in Problem 6.3(3), p. 204. -/
theorem capacity [Nonempty S] (table : S → X → Y) (hu : Universal table) (hM : 2 ≤ Fintype.card Y) :
    Fintype.card X ≤ Fintype.card Y * Fintype.card S ∧ ∀ s : S,
      (Fintype.card X = Fintype.card Y * Fintype.card S ↔
        ∀ y, (bucket table s y).card = Fintype.card S) := by
  have bd s y := (shortening table hu hM s y).1
  constructor
  · let s := Classical.choice ‹Nonempty S›
    simpa [bucket_sum] using (sum_le_sum (s := univ) fun y _ ↦ bd s y)
  · intro s; constructor
    · intro he y; by_contra! h
      have strict := sum_lt_sum (s := univ) (fun i _ ↦ bd s i) ⟨y, mem_univ _, (bd s y).lt_of_ne h⟩
      simp [bucket_sum, he] at strict
    · intro he; rw [← bucket_sum table s]; simp [he]

/-- **Orthogonal seed partitions at capacity.** In a universal table at $N=MD$, any two
distinct seed labels partition the keys into $M^2$ cells of equal cardinal $D/M$. If there
is more than one seed, $M$ divides $D$. Distinct keys that agree at any seed agree at exactly
$D/M$ seeds in total; keys never colliding are not required to have positive agreement.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.3(3), pp. 203–204, asks for the distance interpretation of collisions. The pair and
partition equalities at capacity are additional finite consequences. -/
theorem orthogonal [Nonempty S] (table : S → X → Y) (hu : Universal table) (hM : 2 ≤ Fintype.card Y)
    (full : Fintype.card X = Fintype.card Y * Fintype.card S) :
    (∀ s t : S, s ≠ t → ∀ y z, #{x | table s x = y ∧ table t x = z} =
      Fintype.card S / Fintype.card Y) ∧
    (1 < Fintype.card S → Fintype.card Y ∣ Fintype.card S) ∧
    ∀ x z : X, x ≠ z → (∃ s, table s x = table s z) →
      Fintype.card Y * agreements table x z = Fintype.card S := by
  have sizes s := ((capacity table hu hM).2 s).mp full
  have localEq s y := (shortening table hu hM s y).2 (sizes s y)
  have cell s t (hne : s ≠ t) (y z : Y) :
      Fintype.card Y * #{x | table s x = y ∧ table t x = z} = Fintype.card S := by
    simpa [bucket, filter_filter] using (localEq s y).2 t (Ne.symm hne) z
  refine ⟨?_, ?_, ?_⟩
  · intro s t h y z; rw [← cell s t h y z, Nat.mul_div_cancel_left _ (by omega)]
  · intro h; obtain ⟨s,t,hst⟩ := Fintype.one_lt_card_iff.mp h
    obtain ⟨y,z,_⟩ := Fintype.one_lt_card_iff.mp hM
    exact ⟨_, (cell s t hst y z).symm⟩
  · rintro x z hne ⟨s,hs⟩; apply (localEq s (table s x)).1 x _ z _ hne <;> simp [bucket,hs]

/-- **An attaining affine table.** For a finite field, use pairs $(a,b)$ as keys and one field
element $s$ as seed, returning $a+sb$. Distinct affine functions agree in at most one column.
There are $q^2$ keys, $q$ outputs and $q$ seeds. In particular this meets the cardinality bound
without pairwise independent outputs: the zero key always has output zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.3(3), pp. 203–204, relates collisions to code distance. This example demonstrates
sharpness of the finite shortening bound, not pairwise independence. -/
theorem affine {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    let E := fun (s : F) (x : F × F) ↦ x.1 + s*x.2
    Universal E ∧ Fintype.card (F × F) = Fintype.card F * Fintype.card F ∧
      ∀ s, E s (0,0) = 0 := by
  intro E; refine ⟨?_, Fintype.card_prod _ _, by simp [E]⟩
  intro x z hne
  have hc : agreements E x z ≤ 1 := by
    apply card_le_one.mpr; intro s hs t ht
    have H := (mem_filter.mp hs).2; have H' := (mem_filter.mp ht).2
    dsimp [E] at H H'
    by_contra hst
    have hprod : (s-t)*(x.2-z.2) = 0 := by linear_combination H - H'
    have hz := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hst))
    exact hne (Prod.ext (by simpa [hz] using H) hz)
  simpa using Nat.mul_le_mul_left (Fintype.card F) hc

/-- **A divisibility improvement away from saturation.** With at least two seed labels, if
$M$ does not divide $D$, no single bucket can have size $D$. Therefore all buckets have at
most $D-1$ keys and $N\le M(D-1)$. The divisibility assumption is on integer cardinalities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
p. 179, footnote 2, discusses the asymptotic seed requirement. The rounding improvement is
derived here from an equality case at a single shortened bucket. -/
theorem nondivisible (table : S → X → Y) (hu : Universal table) (hM : 2 ≤ Fintype.card Y)
    (hD : 1 < Fintype.card S) (hn : ¬Fintype.card Y ∣ Fintype.card S) :
    (∀ s y, (bucket table s y).card < Fintype.card S) ∧
      Fintype.card X ≤ Fintype.card Y * (Fintype.card S - 1) := by
  obtain ⟨s₀,t₀,_⟩ := Fintype.one_lt_card_iff.mp hD
  have h s y : (bucket table s y).card < Fintype.card S := by
    obtain ⟨t,ht⟩ := Fintype.exists_ne_of_one_lt_card hD s
    obtain ⟨hle,he⟩ := shortening table hu hM s y
    exact hle.lt_of_ne fun eqv ↦ hn ⟨_, ((he eqv).2 t ht y).symm⟩
  refine ⟨h, ?_⟩
  have H := sum_le_sum (s := univ) fun y _ ↦ (Nat.le_sub_one_of_lt (h s₀ y))
  simpa [bucket_sum] using H

/-- **Seed bits on binary alphabets.** If positive-length outputs have $m$ bits, keys $n$ bits,
and seed labels $d$ bits, the one-over-alphabet collision guarantee forces $n\le m+d$.
This is $d\ge n-m$, not the stronger conclusion $d\ge n$ for every output length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
footnote 2 on p. 179 distinguishes the universal and pairwise independent seed lower bounds. Here
the dependence on the output length is explicit. -/
theorem seed_bits (n m d : ℕ) (hm : 0 < m)
    (table : (Fin d → Bool) → (Fin n → Bool) → (Fin m → Bool)) (hu : Universal table) :
    n ≤ m + d := by
  have hM : 2 ≤ Fintype.card (Fin m → Bool) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
  have hb := (capacity table hu hM).1
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [pow_add] using hb

end MathlibExt.InformationTheory.UniversalSeedCapacity
