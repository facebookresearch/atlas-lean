/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import MathlibExt.Combinatorics.Additive.Basis
public import MathlibExt.Combinatorics.SumsetPartitionErdosProblem741
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Gaps between sums of distinct elements of a basis (Erdős Problem 880)

We use the blocks of Hegyvári, Hennecart and Plagne: an interval followed by isolated
multiples of its length, shifted by the block's starting point. Binary expansions (with a
possible repeated largest power) fill the interval up to the next block. In a distinct sum,
each isolated point contributes its excess over the interval's endpoint at most once.

## References

* N. Hegyvári, F. Hennecart and A. Plagne, [*Answer to a question by Burr and Erdős on restricted
  addition, and related results*](https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf),
  Theorem 1(ii), first assertion (p. 2), and the block construction in its proof (pp. 4–5).
-/

namespace MathlibExt.NumberTheory.RestrictedBasisSumGapsErdosProblem880Wanted

open MathlibExt.Combinatorics.SumsetPartitionErdosProblem741Wanted (HasBoundedGaps)

@[expose] public section

/-- The integers that are sums of at most `k` distinct elements of `A`. -/
def restrictedSums (A : Set ℕ) (k : ℕ) : Set ℕ :=
  {N | ∃ S : Finset ℕ, S.card ≤ k ∧ (S : Set ℕ) ⊆ A ∧ ∑ a ∈ S, a = N}

/-- Erdős Problem 880 (Burr and Erdős) for some order `k ≥ 3`: for every `A ⊆ ℕ` such that every
large integer is a sum of at most `k` elements of `A` (`k (A ∪ {0})` contains all large integers,
`Set.IsAsymptoticAddBasisOfOrder`), the sums of at most `k` distinct elements of `A` have bounded
gaps. -/
def restrictedSumsBoundedGapsHighOrder : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∀ A : Set ℕ, (insert 0 A).IsAsymptoticAddBasisOfOrder k →
    HasBoundedGaps (restrictedSums A k)

end

private def binaryDigit (d a : ℕ) : Prop := a = 0 ∨ ∃ j < d, a = 2 ^ j

private lemma binaryDigit_mono {d e a : ℕ} (h : d ≤ e) (ha : binaryDigit d a) :
    binaryDigit e a := by
  rcases ha with hzero | ⟨j, hj, rfl⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨j, hj.trans_le h, rfl⟩

private lemma binaryDigit_cons {d n a : ℕ} (f : Fin n → ℕ) (ha : binaryDigit d a)
    (hf : ∀ i, binaryDigit d (f i)) (i : Fin (n + 1)) :
    binaryDigit d (Fin.cons (α := fun _ ↦ ℕ) a f i) := by
  refine Fin.cases ?_ ?_ i
  · simpa only [Fin.cons_zero] using ha
  · intro j
    simpa only [Fin.cons_succ] using hf j

private lemma binaryCover (d q : ℕ) (hq : q < 2 ^ d) :
    ∃ f : Fin d → ℕ, (∀ i, binaryDigit d (f i)) ∧ ∑ i, f i = q := by
  induction d generalizing q with
  | zero =>
    have hq0 : q = 0 := by simpa using hq
    subst q
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ d ih =>
    rw [pow_succ] at hq
    by_cases h : q < 2 ^ d
    · obtain ⟨f, hf, hsum⟩ := ih q h
      refine ⟨Fin.cons 0 f, binaryDigit_cons f (Or.inl rfl) fun i ↦ ?_, ?_⟩
      · exact binaryDigit_mono (Nat.le_succ _) (hf i)
      · simp [Fin.sum_univ_succ, hsum]
    · obtain ⟨f, hf, hsum⟩ := ih (q - 2 ^ d) (by omega)
      refine ⟨Fin.cons (2 ^ d) f, binaryDigit_cons f (Or.inr ⟨d, Nat.lt_succ_self _, rfl⟩)
        fun i ↦ ?_, ?_⟩
      · exact binaryDigit_mono (Nat.le_succ _) (hf i)
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]
        omega

-- Below the all-ones binary word, one fewer summand suffices.
private lemma binaryCoverShort (d q : ℕ) (hq : q + 1 < 2 ^ (d + 1)) :
    ∃ f : Fin d → ℕ, (∀ i, binaryDigit (d + 1) (f i)) ∧ ∑ i, f i = q := by
  induction d generalizing q with
  | zero =>
    have hq0 : q = 0 := by simp only [zero_add, pow_one] at hq; omega
    subst q
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩
  | succ d ih =>
    rw [pow_succ] at hq
    by_cases h : q < 2 ^ (d + 1)
    · obtain ⟨f, hf, hsum⟩ := binaryCover (d + 1) q h
      exact ⟨f, fun i ↦ binaryDigit_mono (Nat.le_succ _) (hf i), hsum⟩
    · obtain ⟨f, hf, hsum⟩ := ih (q - 2 ^ (d + 1)) (by omega)
      refine ⟨Fin.cons (2 ^ (d + 1)) f,
        binaryDigit_cons f (Or.inr ⟨d + 1, Nat.lt_succ_self _, rfl⟩) fun i ↦ ?_, ?_⟩
      · exact binaryDigit_mono (Nat.le_succ _) (hf i)
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]
        omega

private lemma quotientCover (d q : ℕ) (hq : q < 2 * 2 ^ d + (2 ^ d - 1)) :
    ∃ f : Fin (d + 1) → ℕ, (∀ i, binaryDigit (d + 1) (f i)) ∧ ∑ i, f i = q := by
  have hp : 0 < (2 : ℕ) ^ d := pow_pos (by decide) _
  by_cases h : q + 1 < 2 ^ (d + 1)
  · obtain ⟨f, hf, hsum⟩ := binaryCoverShort d q h
    exact ⟨Fin.cons 0 f, binaryDigit_cons f (Or.inl rfl) hf, by simp [Fin.sum_univ_succ, hsum]⟩
  · rw [pow_succ] at h
    obtain ⟨f, hf, hsum⟩ := binaryCoverShort d (q - 2 ^ d) (by rw [pow_succ]; omega)
    refine ⟨Fin.cons (2 ^ d) f, binaryDigit_cons f (Or.inr ⟨d, Nat.lt_succ_self _, rfl⟩) hf, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hsum]
    omega

-- The order is `d + 2`; a block starts at `x` and has interval part `[x, x + x²]`.
private def blockEnd (d x : ℕ) : ℕ := (2 * 2 ^ d + (2 ^ d - 1)) * x ^ 2 + (d + 2) * x

private def scale (d : ℕ) : ℕ → ℕ
  | 0 => d + 2
  | n + 1 => blockEnd d (scale d n)

private def inBlock (d x a : ℕ) : Prop :=
  a ∈ Set.Icc x (x + x ^ 2) ∨ ∃ j < d, a = x + 2 ^ (j + 1) * x ^ 2

private def candidate (d : ℕ) : Set ℕ := {a | ∃ n, inBlock d (scale d n) a}

private lemma scale_succ (d n : ℕ) : scale d (n + 1) = blockEnd d (scale d n) := rfl

private lemma scale_ge (d n : ℕ) : d + 2 + n ≤ scale d n := by
  induction n with
  | zero => simp [scale]
  | succ n ih =>
    rw [scale_succ, blockEnd]
    have h : 2 * scale d n ≤ (d + 2) * scale d n := Nat.mul_le_mul_right _ (by omega)
    omega

private lemma scale_mono (d : ℕ) : Monotone (scale d) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [scale_succ, blockEnd]
  have h : 2 * scale d n ≤ (d + 2) * scale d n := Nat.mul_le_mul_right _ (by omega)
  omega

private lemma block_lower {d x a : ℕ} (ha : inBlock d x a) : x ≤ a := by
  rcases ha with h | ⟨j, _, rfl⟩
  · exact h.1
  · omega

private lemma block_upper {d x a : ℕ} (hx : 0 < x) (ha : inBlock d x a) : a < blockEnd d x := by
  have hp : 0 < (2 : ℕ) ^ d := pow_pos (by decide) _
  have hmul : 2 * x ≤ (d + 2) * x := Nat.mul_le_mul_right _ (by omega)
  have hbound : a ≤ x + 2 ^ d * x ^ 2 := by
    rcases ha with h | ⟨j, hj, rfl⟩
    · have h' := Nat.mul_le_mul_right (x ^ 2) (show 1 ≤ 2 ^ d by omega)
      simp only [one_mul] at h'
      exact h.2.trans (Nat.add_le_add_left h' _)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega : j + 1 ≤ d))) _
  have hlarge : 2 ^ d * x ^ 2 ≤ (2 * 2 ^ d + (2 ^ d - 1)) * x ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  unfold blockEnd
  omega

private lemma digit_mem {d x a : ℕ} (ha : binaryDigit (d + 1) a) :
    inBlock d x (x + a * x ^ 2) := by
  rcases ha with rfl | ⟨j, hj, rfl⟩
  · left
    simp
  · cases j with
    | zero => left; simp
    | succ j => exact Or.inr ⟨j, by omega, rfl⟩

private lemma block_cover (d n y : ℕ) (hl : scale d n ≤ y) (hu : y < scale d (n + 1)) :
    ∃ f : Fin (d + 2) → ℕ, (∀ i, f i ∈ insert 0 (candidate d)) ∧ ∑ i, f i = y := by
  let x := scale d n
  change x ≤ y at hl
  rw [scale_succ] at hu
  change y < blockEnd d x at hu
  have hx : d + 2 ≤ x := le_trans (Nat.le_add_right _ _) (scale_ge d n)
  by_cases h : y < (d + 2) * x
  · have hy : y ∈ candidate d := by
      have hmul : (d + 2) * x ≤ x * x := Nat.mul_le_mul_right _ hx
      refine ⟨n, Or.inl ?_⟩
      change x ≤ y ∧ y ≤ x + x ^ 2
      rw [pow_two]
      omega
    refine ⟨Fin.cons y (fun _ ↦ 0), ?_, by simp [Fin.sum_univ_succ]⟩
    intro i
    refine Fin.cases ?_ ?_ i
    · simpa only [Fin.cons_zero] using Set.mem_insert_of_mem 0 hy
    · intro j
      simp only [Fin.cons_succ, Set.mem_insert_iff, true_or]
  · let v := y - (d + 2) * x
    let q := v / x ^ 2
    let r := v % x ^ 2
    have hpos : 0 < x ^ 2 := pow_pos (by omega) _
    have hr : r < x ^ 2 := Nat.mod_lt v hpos
    have hdiv : q * x ^ 2 + r = v := by
      simpa only [q, r, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div v (x ^ 2)
    have hv : v < (2 * 2 ^ d + (2 ^ d - 1)) * x ^ 2 := by
      unfold blockEnd at hu
      dsimp only [v]
      omega
    have hq : q < 2 * 2 ^ d + (2 ^ d - 1) := (Nat.div_lt_iff_lt_mul hpos).2 hv
    obtain ⟨f, hf, hsum⟩ := quotientCover d q hq
    refine ⟨Fin.cons (x + r) (fun i ↦ x + f i * x ^ 2), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · rw [Fin.cons_zero]
        apply Set.mem_insert_of_mem
        refine ⟨n, Or.inl ?_⟩
        change x ≤ x + r ∧ x + r ≤ x + x ^ 2
        exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hr.le _⟩
      · intro j
        rw [Fin.cons_succ]
        exact Set.mem_insert_of_mem 0 ⟨n, digit_mem (hf j)⟩
    · simp only [Fin.sum_univ_succ (n := d + 1), Fin.cons_zero, Fin.cons_succ,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, hsum]
      change x + r + ((d + 1) * x + q * x ^ 2) = y
      have heq : (d + 1) * x + x = (d + 2) * x := by ring
      dsimp only [v] at hdiv
      omega

private lemma candidate_basis (d : ℕ) :
    (insert 0 (candidate d)).IsAsymptoticAddBasisOfOrder (d + 2) := by
  rw [Set.isAsymptoticAddBasisOfOrder_iff_sum, Nat.cofinite_eq_atTop]
  refine Filter.eventually_atTop.2 ⟨d + 2, fun y hy ↦ ?_⟩
  have h (n : ℕ) (hyn : y < scale d n) : ∃ f : Fin (d + 2) → ℕ,
      (∀ i, f i ∈ insert 0 (candidate d)) ∧ ∑ i, f i = y := by
    induction n with
    | zero => simp only [scale] at hyn; omega
    | succ n ih =>
      by_cases hny : y < scale d n
      · exact ih hny
      · exact block_cover d n y (by omega) hyn
  obtain ⟨f, hf, hsum⟩ := h (y + 1) (by have := scale_ge d (y + 1); omega)
  exact ⟨f, hf, hsum⟩

private lemma candidate_below_next {d n a : ℕ} (ha : a ∈ candidate d)
    (h : a < scale d (n + 1)) :
    a ≤ scale d n + (scale d n) ^ 2 ∨
      ∃ j < d, a = scale d n + 2 ^ (j + 1) * (scale d n) ^ 2 := by
  obtain ⟨m, hm⟩ := ha
  have hmn : m ≤ n := by
    by_contra! hn
    exact (not_le_of_gt h) ((scale_mono d (by omega : n + 1 ≤ m)).trans (block_lower hm))
  rcases lt_or_eq_of_le hmn with hlt | rfl
  · have hprev := block_upper (by have := scale_ge d m; omega) hm
    rw [← scale_succ] at hprev
    have hmono := scale_mono d (by omega : m + 1 ≤ n)
    exact Or.inl (by omega)
  · exact hm.imp (fun hinterval ↦ hinterval.2) id

-- Charge each isolated point only for its excess over the interval endpoint.
private def excess (d x a : ℕ) : ℕ :=
  ∑ j ∈ Finset.range d, if x + 2 ^ (j + 1) * x ^ 2 = a then (2 ^ (j + 1) - 1) * x ^ 2 else 0

private lemma le_endpoint_add_excess {d x a : ℕ} (ha : a ≤ x + x ^ 2 ∨
    ∃ j < d, a = x + 2 ^ (j + 1) * x ^ 2) : a ≤ x + x ^ 2 + excess d x a := by
  rcases ha with h | ⟨j, hj, rfl⟩
  · omega
  · have he : (2 ^ (j + 1) - 1) * x ^ 2 ≤ excess d x (x + 2 ^ (j + 1) * x ^ 2) := by
      let charge (i : ℕ) :=
        if x + 2 ^ (i + 1) * x ^ 2 = x + 2 ^ (j + 1) * x ^ 2 then
          (2 ^ (i + 1) - 1) * x ^ 2 else 0
      change (2 ^ (j + 1) - 1) * x ^ 2 ≤ ∑ i ∈ Finset.range d, charge i
      have heq : charge j = (2 ^ (j + 1) - 1) * x ^ 2 := by simp [charge]
      rw [← heq]
      exact Finset.single_le_sum (fun i _ ↦ Nat.zero_le (charge i)) (Finset.mem_range.2 hj)
    have hp : 0 < (2 : ℕ) ^ (j + 1) := pow_pos (by decide) _
    have heq : ((2 : ℕ) ^ (j + 1) - 1) + 1 = 2 ^ (j + 1) := by omega
    have hmul := congrArg (· * x ^ 2) heq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private lemma sum_excess_le (d x : ℕ) (S : Finset ℕ) :
    ∑ a ∈ S, excess d x a ≤ (∑ j ∈ Finset.range d, ((2 : ℕ) ^ (j + 1) - 1)) * x ^ 2 := by
  unfold excess
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_ite_eq]
  split <;> simp

private lemma sum_excess_coeff (d : ℕ) :
    (∑ j ∈ Finset.range d, ((2 : ℕ) ^ (j + 1) - 1)) + (d + 2) = 2 * 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hpow : (2 : ℕ) ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, Nat.mul_comm]
    have hpow' : (2 : ℕ) ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
    rw [Finset.sum_range_succ]
    have hp : 0 < (2 : ℕ) ^ d := pow_pos (by decide) _
    omega

private def restrictedCeiling (d x : ℕ) : ℕ := (2 * 2 ^ d) * x ^ 2 + (d + 2) * x

private lemma restricted_sum_le {d n : ℕ} {S : Finset ℕ} (hcard : S.card ≤ d + 2)
    (hmem : ∀ a ∈ S, a ∈ candidate d) (hbelow : ∀ a ∈ S, a < scale d (n + 1)) :
    ∑ a ∈ S, a ≤ restrictedCeiling d (scale d n) := by
  let x := scale d n
  let c := ∑ j ∈ Finset.range d, ((2 : ℕ) ^ (j + 1) - 1)
  have hsum : ∑ a ∈ S, a ≤ ∑ a ∈ S, (x + x ^ 2 + excess d x a) :=
    Finset.sum_le_sum fun a ha ↦
      le_endpoint_add_excess (candidate_below_next (hmem a ha) (hbelow a ha))
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hsize := Nat.mul_le_mul_right (x + x ^ 2) hcard
  have hcoeff : c + (d + 2) = 2 * 2 ^ d := sum_excess_coeff d
  calc
    ∑ a ∈ S, a ≤ S.card * (x + x ^ 2) + ∑ a ∈ S, excess d x a := hsum
    _ ≤ (d + 2) * (x + x ^ 2) + c * x ^ 2 := Nat.add_le_add hsize (sum_excess_le d x S)
    _ = restrictedCeiling d x := by rw [restrictedCeiling, ← hcoeff]; ring

private lemma candidate_gap (d : ℕ) (hd : 1 ≤ d) (g : ℕ) :
    ∃ x, ∀ y ∈ restrictedSums (candidate d) (d + 2), x ≤ y → x + g ≤ y := by
  let n := g
  let x := scale d n
  have hx : g + 1 ≤ x := by
    have h := scale_ge d n
    change d + 2 + g ≤ x at h
    omega
  have hp : 2 ≤ (2 : ℕ) ^ d := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd
  have hwide : g + 1 ≤ (2 ^ d - 1) * x ^ 2 := calc
    g + 1 ≤ x := hx
    _ ≤ x ^ 2 := by
      rw [pow_two]
      simpa only [one_mul] using Nat.mul_le_mul_right x (by omega : 1 ≤ x)
    _ ≤ (2 ^ d - 1) * x ^ 2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (x ^ 2) (by omega : 1 ≤ 2 ^ d - 1)
  have hgap : restrictedCeiling d x + 1 + g ≤ scale d (n + 1) := by
    rw [scale_succ]
    change restrictedCeiling d x + 1 + g ≤ blockEnd d x
    rw [blockEnd, restrictedCeiling, Nat.add_mul (2 * 2 ^ d) (2 ^ d - 1)]
    omega
  refine ⟨restrictedCeiling d x + 1, fun y hy hl ↦ ?_⟩
  by_contra! hu
  obtain ⟨S, hcard, hsub, hsum⟩ := hy
  have hbelow (a : ℕ) (ha : a ∈ S) : a < scale d (n + 1) := by
    have hle : a ≤ ∑ b ∈ S, b := Finset.single_le_sum (fun b _ ↦ Nat.zero_le b) ha
    omega
  have hle := restricted_sum_le (n := n) hcard (fun a ha ↦ hsub ha) hbelow
  change (∑ a ∈ S, a) ≤ restrictedCeiling d x at hle
  omega

/--
Resolved false: Hegyvári, Hennecart and Plagne proved that for every `h ≥ 3` some `A` such that
every large integer is a sum of at most `h` elements of `A` has sums of at most `h` distinct
elements with unbounded gaps (Theorem 1(ii)), while for `h = 2` the gaps are eventually at most `2`
(Theorem 1(i)); erdosproblems.com/880 records the answer no for `k ≥ 3`. Source: T. F. Bloom, Erdős
Problems, Problem #880, https://www.erdosproblems.com/880 (status PROVED); resolution: N. Hegyvári,
F. Hennecart and A. Plagne, Answer to a question by Burr and Erdős on restricted addition, and
related results, Combin. Probab. Comput. 16 (2007), 747-756, Theorem 1(ii): for every h ≥ 3 there is
a set A with h({0} ∪ A) ∼ ℕ such that A ∪ 2 × A ∪ ⋯ ∪ h × A, the sums of at most h pairwise distinct
elements, has lim sup of consecutive gaps Δ = +∞; Theorem 1(i): if A ∪ 2A ∼ ℕ then Δ(A ∪ 2 × A) ≤ 2,
https://www.cmls.polytechnique.fr/perso/plagne/Erdos-Burr.pdf.
-/
public theorem restrictedSumsBoundedGapsHighOrder_refuted :
    ¬ restrictedSumsBoundedGapsHighOrder := by
  rintro ⟨k, hk, h⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d + 2 := ⟨k - 2, by omega⟩
  have hd : 1 ≤ d := by omega
  obtain ⟨g, hg⟩ := h (candidate d) (candidate_basis d)
  obtain ⟨x, hx⟩ := candidate_gap d hd g
  obtain ⟨y, hy, hxy, hy'⟩ := hg x
  exact (not_le_of_gt hy') (hx y hy hxy)

end MathlibExt.NumberTheory.RestrictedBasisSumGapsErdosProblem880Wanted
