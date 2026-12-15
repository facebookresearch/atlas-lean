/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Equiv.Nat
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.NumberTheory.FLT.Four
import Mathlib.FieldTheory.KummerExtension
import Mathlib.Data.Rat.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.SiegelsLemma
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Additive complements of the 256-th powers

This file proves Erdős Problem 477 as `MathlibExt.Combinatorics.ErdosProblem477Wanted.conjecture`
states it, which moves here from `WantedExt` with its statement: for `f = X ^ 256` there is a set
`A` of integers such that every integer is `a + f(k)` with `a ∈ A` for exactly one pair
`(a, f(k))`.

## Proof

1. **Greedy complement** (the construction in [Bloom, *Erdős Problem #477*, exposition last edited
   5 September 2026][bloom2026erdos477]). If every finite set `C` disjoint from `B` has some
   `b ∈ B` with `(b - C) ∩ (B - B) = ∅`, enumerate the integers and cover each one in turn by a
   translate of `B`, keeping the translates disjoint.
2. **The escape condition from a count** (same exposition). It holds for `B` the positive
   `d`-th powers as soon as, for every `c` that is not a `d`-th power, the `x < N` with
   `x ^ d - c ∈ B - B` number `o(N)`. Derived here: for even `d` the range of `k ↦ k ^ d` on `ℤ`
   is the set of natural `d`-th powers, and the representations with a zero base concern at most
   `|c| + 1` values of `x`.
3. **The count for `d = 256`** (derived here; the box is the one in the exposition). For
   `x > |c|` a solution of `x ^ d - c = y ^ d - z ^ d` with `y, z > 0` has `z < y` and
   `y ^ (d - 1) ≤ x ^ d - c`, so the points lie in a box of side `B ≍ N ^ (256 / 255)`. The
   points of
   `y ^ 256 = x ^ 256 + z ^ 256 - c` in `[-B, B] ^ 3` number `O(B ^ (2/3 + 3D/e))`, where
   `D = 6417285120` and `e = 64772567328`:
   * Fix a prime `p ≍ B ^ (D / e)`. The `256 ^ 3` values of the monomials `x ^ i y ^ j z ^ l`
     (`i, j, l < 256`) at `256 ^ 3` points of one residue class modulo `p` form a matrix whose
     determinant is divisible by `p ^ e` (a coordinate prime to `p` is a fixed Newton polynomial
     in the two others modulo `p ^ e`) and smaller than `p ^ e`, hence zero. Siegel's lemma then
     gives a nonzero integer polynomial `G` of `y`-degree below `256`, with coefficients
     polynomial in `B`, vanishing on the class.
   * The resultant in `y` of `y ^ 256 - (x ^ 256 + z ^ 256 - c)` and `G` is nonzero, since
     `Y ^ 256 - a` is irreducible over `ℚ` when neither `a` nor `-a` is a square.
   * Its zeros in the box: modulo a prime `p'` in `(P₀, 4 P₀]` with `P₀ ≍ B ^ (2/3)`, chosen by
     averaging `log p'` against Chebyshev's bound, zeros of equal order in one residue class lie
     on one line, giving `O(B ^ (2/3))` zeros off the lines contained in the zero set. Over each
     of the boundedly many such lines, the points of the surface lie on a plane curve; modulo a
     second prime of size `≍ B ^ (2/3)` they again fall on lines, and a line through two of them
     meets the surface in at most `256` points, by Fermat's theorem for fourth powers.
   * Summing over the `p ^ 3` classes, `(2/3 + 3D/e) · 256/255 < 1`, so the count is `o(N)`.

The exposition derives the count of step 3 from [Salberger, *Counting rational points on
projective varieties* (Theorem 3.16, pp. 1112–1113)][salberger2023counting]; this file proves the
case it needs directly and assumes no counting theorem.

## References

* [T. F. Bloom, *Erdős Problem #477* (exposition, last edited 5 September 2026)][bloom2026erdos477]
* [P. Salberger, *Counting rational points on projective varieties*
  (Theorem 3.16, pp. 1112–1113)][salberger2023counting]
-/

@[expose] public section

namespace MathlibExt.Combinatorics.AdditiveComplementPowers

open Pointwise

/- The escape condition: every finite set `C` disjoint from `B` has some `b ∈ B` with
`(b - C) ∩ (B - B) = ∅`. -/
private def Escapes (B : Set ℤ) : Prop :=
  ∀ C : Finset ℤ, (∀ c ∈ C, c ∉ B) → ∃ b ∈ B, ∀ c ∈ C, b - c ∉ B - B

-- A finite set `A` whose translates of `B` are pairwise disjoint.
private def Direct (B : Set ℤ) (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, a - a' ∈ B - B → a = a'

private theorem sub_mem_sub_symm {B : Set ℤ} {x : ℤ} (h : x ∈ B - B) : -x ∈ B - B := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h
  exact ⟨v, hv, u, hu, by ring⟩

-- One step: cover `z` if it is not yet covered, keeping the sum direct.
private theorem step {B : Set ℤ} (hB : Escapes B) (A : Finset ℤ) (hA : Direct B A) (z : ℤ) :
    ∃ A' : Finset ℤ, A ⊆ A' ∧ Direct B A' ∧ ∃ a ∈ A', z - a ∈ B := by
  classical
  by_cases hz : ∃ a ∈ A, z - a ∈ B
  · exact ⟨A, subset_rfl, hA, hz⟩
  · simp only [not_exists, not_and] at hz
    obtain ⟨b, hb, hbC⟩ := hB (A.image fun a => z - a) (by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      exact hz a ha)
    have hfar : ∀ a' ∈ A, (z - b) - a' ∉ B - B := by
      intro a' ha' h
      have := hbC (z - a') (Finset.mem_image_of_mem _ ha')
      apply this
      have h2 := sub_mem_sub_symm h
      convert h2 using 1
      ring
    refine ⟨insert (z - b) A, Finset.subset_insert _ _, ?_, z - b, Finset.mem_insert_self _ _,
      by simpa using hb⟩
    intro a ha a' ha' h
    rw [Finset.mem_insert] at ha ha'
    rcases ha with rfl | ha <;> rcases ha' with rfl | ha'
    · rfl
    · exact absurd h (hfar a' ha')
    · exact absurd (sub_mem_sub_symm h) (by simpa using hfar a ha)
    · exact hA a ha a' ha' h

open Classical in
-- The greedy choice: cover `z`, keeping the sum direct.
private noncomputable def next {B : Set ℤ} (hB : Escapes B) (A : Finset ℤ) (z : ℤ) : Finset ℤ :=
  if h : Direct B A then Classical.choose (step hB A h z) else A

private theorem next_spec {B : Set ℤ} (hB : Escapes B) (A : Finset ℤ) (hA : Direct B A) (z : ℤ) :
    A ⊆ next hB A z ∧ Direct B (next hB A z) ∧ ∃ a ∈ next hB A z, z - a ∈ B := by
  classical
  rw [next, dite_eq_left_of_eq_true (eq_true hA)]
  exact Classical.choose_spec (step hB A hA z)

-- The finite sets of the construction, along an enumeration `e` of `ℤ`.
private noncomputable def seq {B : Set ℤ} (hB : Escapes B) (e : ℕ → ℤ) : ℕ → Finset ℤ
  | 0 => ∅
  | n + 1 => next hB (seq hB e n) (e n)

private theorem seq_direct {B : Set ℤ} (hB : Escapes B) (e : ℕ → ℤ) (n : ℕ) :
    Direct B (seq hB e n) := by
  induction n with
  | zero => intro a ha; simp [seq] at ha
  | succ n ih => exact (next_spec hB _ ih (e n)).2.1

private theorem seq_mono {B : Set ℤ} (hB : Escapes B) (e : ℕ → ℤ) :
    Monotone (seq hB e) :=
  monotone_nat_of_le_succ fun n => (next_spec hB _ (seq_direct hB e n) (e n)).1

/- **Greedy direct complement.** If every finite set `C` disjoint from `B` has some `b ∈ B` with
`(b - C) ∩ (B - B) = ∅`, then there is a set `A` such that every integer `n` is `a + b` for exactly
one pair `(a, b)` with `a ∈ A` and `b ∈ B`. -/
private theorem exists_unique_add_of_escapes {B : Set ℤ} (hB : Escapes B) :
    ∃ A : Set ℤ, ∀ n : ℤ, ∃! p : ℤ × ℤ, p.1 ∈ A ∧ p.2 ∈ B ∧ n = p.1 + p.2 := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℤ, Function.Surjective e :=
    ⟨Equiv.intEquivNat.symm, Equiv.intEquivNat.symm.surjective⟩
  refine ⟨⋃ n, (seq hB e n : Set ℤ), fun z => ?_⟩
  obtain ⟨n, rfl⟩ := he z
  obtain ⟨a, ha, hb⟩ := (next_spec hB _ (seq_direct hB e n) (e n)).2.2
  refine ⟨(a, e n - a), ⟨Set.mem_iUnion.mpr ⟨n + 1, ha⟩, hb, by ring⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hsum⟩
  simp only at ha' hb' hsum
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha'
  have hai : a ∈ seq hB e (max i (n + 1)) := seq_mono hB e (le_max_right _ _) ha
  have hai' : a' ∈ seq hB e (max i (n + 1)) := seq_mono hB e (le_max_left _ _) hi
  have hdiff : a' - a ∈ B - B := ⟨e n - a, hb, b', hb', by linarith⟩
  have := seq_direct hB e _ a' hai' a hai hdiff
  subst this
  ext
  · rfl
  · simp only
    linarith

/-! ### Even powers -/

open Classical in
/- The counting input that the proof needs: for every integer `c` that is not a `d`-th power of a
natural number, and every `K`, eventually `K` times the number of `x < N` with
`x ^ d - c = y ^ d - z ^ d` for some natural `y, z` is less than `N`. -/
private def ShiftedPowerSparse (d : ℕ) : Prop :=
  ∀ c : ℤ, (∀ n : ℕ, (n : ℤ) ^ d ≠ c) → ∀ K : ℕ, ∀ᶠ N in Filter.atTop,
    K * ((Finset.range N).filter fun x : ℕ =>
      ∃ y z : ℕ, (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d).card < N

private theorem mem_sub_iff {d : ℕ} {t : ℤ} :
    t ∈ Set.range (fun n : ℕ => (n : ℤ) ^ d) - Set.range (fun n : ℕ => (n : ℤ) ^ d) ↔
      ∃ y z : ℕ, t = (y : ℤ) ^ d - (z : ℤ) ^ d := by
  constructor
  · rintro ⟨u, ⟨y, rfl⟩, v, ⟨z, rfl⟩, rfl⟩
    exact ⟨y, z, rfl⟩
  · rintro ⟨y, z, rfl⟩
    exact ⟨_, ⟨y, rfl⟩, _, ⟨z, rfl⟩, rfl⟩

private theorem escapes_of_shiftedPowerSparse {d : ℕ} (h : ShiftedPowerSparse d) :
    Escapes (Set.range fun n : ℕ => (n : ℤ) ^ d) := by
  classical
  intro C hC
  set K := C.card + 1
  have hev : ∀ᶠ N in Filter.atTop, ∀ c ∈ C, K * ((Finset.range N).filter fun x : ℕ =>
      ∃ y z : ℕ, (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d).card < N :=
    (Filter.eventually_all_finset C).mpr fun c hc =>
      h c (fun n hn => hC c hc ⟨n, hn⟩) K
  obtain ⟨N, hN⟩ := (hev.and (Filter.eventually_gt_atTop 0)).exists
  set bad := C.biUnion fun c => (Finset.range N).filter fun x : ℕ =>
    ∃ y z : ℕ, (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d
  have hcard : bad.card < N := by
    have h1 : K * bad.card ≤ ∑ c ∈ C, K * ((Finset.range N).filter fun x : ℕ =>
        ∃ y z : ℕ, (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d).card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ Finset.card_biUnion_le
    have h2 : ∑ c ∈ C, K * ((Finset.range N).filter fun x : ℕ =>
        ∃ y z : ℕ, (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d).card ≤ C.card * N := by
      calc _ ≤ ∑ _c ∈ C, N := Finset.sum_le_sum fun c hc => (hN.1 c hc).le
        _ = C.card * N := by rw [Finset.sum_const, smul_eq_mul]
    by_contra hge
    push Not at hge
    have : K * N ≤ C.card * N := (Nat.mul_le_mul_left K hge).trans (h1.trans h2)
    have hK : C.card < K := Nat.lt_succ_self _
    exact absurd this (not_le.mpr (Nat.mul_lt_mul_of_pos_right hK hN.2))
  obtain ⟨x, hxN, hxbad⟩ : ∃ x ∈ Finset.range N, x ∉ bad := by
    by_contra hall
    push Not at hall
    exact absurd (Finset.card_le_card (fun x hx => hall x hx)) (by simpa using hcard)
  refine ⟨(x : ℤ) ^ d, ⟨x, rfl⟩, fun c hc hmem => hxbad ?_⟩
  rw [mem_sub_iff] at hmem
  exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨hxN, hmem⟩⟩

/- For even `d`, the values of `X ^ d` at the integers are the `d`-th powers of the natural
numbers. -/
private theorem range_eval_X_pow_of_even {d : ℕ} (hd : Even d) :
    Set.range (fun k : ℤ => Polynomial.eval k (Polynomial.X ^ d : Polynomial ℤ)) =
      Set.range fun n : ℕ => (n : ℤ) ^ d := by
  ext t
  simp only [Set.mem_range, Polynomial.eval_pow, Polynomial.eval_X]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.natAbs, by rw [Int.natCast_natAbs, Even.pow_abs hd k]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, rfl⟩

/- **Erdős Problem 477, from the counting input.** If `d ≥ 2` is even and the shifted
`d`-th power equation has few solutions (`ShiftedPowerSparse d`), then there are a polynomial
`f = X ^ d` of degree at least `2` and a set `A` of integers such that every integer is `a + b`
for exactly one pair with `a ∈ A` and `b` a value of `f` at an integer. -/
private theorem exists_of_shiftedPowerSparse {d : ℕ} (hd : Even d) (h2 : 2 ≤ d)
    (h : ShiftedPowerSparse d) :
    ∃ (f : Polynomial ℤ) (A : Set ℤ),
      (↑(2 : ℕ) : WithBot ℕ) ≤ Polynomial.degree f ∧
        ∀ n : ℤ, ∃! p : ℤ × ℤ, p.1 ∈ A ∧
          p.2 ∈ Set.range (fun k : ℤ => Polynomial.eval k f) ∧ n = p.1 + p.2 := by
  obtain ⟨A, hA⟩ := exists_unique_add_of_escapes (escapes_of_shiftedPowerSparse h)
  refine ⟨Polynomial.X ^ d, A, ?_, ?_⟩
  · rw [Polynomial.degree_X_pow]
    exact_mod_cast h2
  · rw [range_eval_X_pow_of_even hd]
    exact hA

/-! ### Zero bases -/

open Classical in
/- `ShiftedPowerSparse` with positive bases `y` and `z`, as in the source's count. -/
private def ShiftedPowerSparsePos (d : ℕ) : Prop :=
  ∀ c : ℤ, (∀ n : ℕ, (n : ℤ) ^ d ≠ c) → ∀ K : ℕ, ∀ᶠ N in Filter.atTop,
    K * ((Finset.range N).filter fun x : ℕ =>
      ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d).card < N

private theorem pow_le_pow_sub_pow {x y : ℕ} (hyx : y < x) (k : ℕ) :
    (x : ℤ) ^ k ≤ (x : ℤ) ^ (k + 1) - (y : ℤ) ^ (k + 1) := by
  have hxy : (y : ℤ) + 1 ≤ x := by exact_mod_cast hyx
  have hy0 : (0 : ℤ) ≤ y := Int.natCast_nonneg y
  induction k with
  | zero => simp only [pow_zero, zero_add, pow_one]; linarith
  | succ k ih =>
    have hyk : (0 : ℤ) ≤ (y : ℤ) ^ (k + 1) := pow_nonneg hy0 _
    have h1 : (x : ℤ) ^ (k + 1 + 1) - (y : ℤ) ^ (k + 1 + 1) =
        x * ((x : ℤ) ^ (k + 1) - (y : ℤ) ^ (k + 1)) + (x - y) * (y : ℤ) ^ (k + 1) := by ring
    have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
    have e : (x : ℤ) ^ (k + 1) = x * (x : ℤ) ^ k := pow_succ' _ _
    have f1 := mul_le_mul_of_nonneg_left ih hx0
    have f2 := mul_nonneg (sub_nonneg.mpr (by linarith : (y : ℤ) ≤ x)) hyk
    rw [h1]
    linarith

-- With a zero base, `x ≤ |c|`.
private theorem le_natAbs_of_zero_base {d : ℕ} (hd : 2 ≤ d) {c : ℤ}
    (hc : ∀ n : ℕ, (n : ℤ) ^ d ≠ c) {x y z : ℕ}
    (h : (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d) (h0 : y = 0 ∨ z = 0) :
    x ≤ c.natAbs := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 + 1 := ⟨d - 2, by omega⟩
  have hxk : (x : ℤ) ≤ (x : ℤ) ^ (k + 1) := by
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx; simp
    · exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero k) x
  have hxk2 : (x : ℤ) ^ (k + 1) ≤ (x : ℤ) ^ (k + 1 + 1) := by
    rcases Nat.eq_zero_or_pos x with hx | hx
    · subst hx; simp
    · exact_mod_cast Nat.pow_le_pow_right hx (Nat.le_succ _)
  have habs : (c : ℤ) ≤ c.natAbs ∧ -(c : ℤ) ≤ c.natAbs := by
    rw [← Int.abs_eq_natAbs]
    exact ⟨le_abs_self c, neg_le_abs c⟩
  suffices (x : ℤ) ≤ c.natAbs by exact_mod_cast this
  rcases h0 with rfl | rfl
  · have hz : (0 : ℤ) ≤ (z : ℤ) ^ (k + 1 + 1) := pow_nonneg (Int.natCast_nonneg z) _
    simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_sub] at h
    linarith
  · simp only [Nat.cast_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, sub_zero] at h
    rcases lt_trichotomy y x with hyx | hyx | hyx
    · have := pow_le_pow_sub_pow hyx (k + 1)
      linarith
    · subst hyx
      have hc0 : c = 0 := by linarith
      exact absurd (by simp [hc0]) (hc 0)
    · have := pow_le_pow_sub_pow hyx (k + 1)
      have hxy : (x : ℤ) ≤ y := by exact_mod_cast hyx.le
      have hyk : (y : ℤ) ≤ (y : ℤ) ^ (k + 1) := by
        rcases Nat.eq_zero_or_pos y with hy | hy
        · subst hy; simp
        · exact_mod_cast Nat.le_self_pow (Nat.succ_ne_zero k) y
      linarith

/- **Zero bases.** For `d ≥ 2`, the count with positive bases controls the count with natural
bases: a zero base `y` or `z` leaves at most `|c| + 1` values of `x`. -/
private theorem shiftedPowerSparse_of_pos {d : ℕ} (hd : 2 ≤ d) (h : ShiftedPowerSparsePos d) :
    ShiftedPowerSparse d := by
  classical
  intro c hc K
  have hev := h c hc (2 * K)
  filter_upwards [hev, Filter.eventually_gt_atTop (2 * K * (c.natAbs + 1))] with N hN hN'
  have hsub : ((Finset.range N).filter fun x : ℕ =>
      ∃ y z : ℕ, (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d) ⊆
      ((Finset.range N).filter fun x : ℕ =>
        ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d) ∪
        Finset.range (c.natAbs + 1) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxN, y, z, hyz⟩ := hx
    refine Finset.mem_union.mpr ?_
    by_cases hpos : 0 < y ∧ 0 < z
    · exact Or.inl (Finset.mem_filter.mpr ⟨hxN, y, z, hpos.1, hpos.2, hyz⟩)
    · right
      have h0 : y = 0 ∨ z = 0 := by omega
      have := le_natAbs_of_zero_base hd hc hyz h0
      exact Finset.mem_range.mpr (by omega)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hcard
  have : 2 * (K * ((Finset.range N).filter fun x : ℕ =>
      ∃ y z : ℕ, (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d).card) < 2 * N := by
    calc 2 * (K * _) ≤ 2 * K * ((Finset.range N).filter fun x : ℕ =>
          ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d).card +
          2 * K * (c.natAbs + 1) := by
          rw [← mul_add, mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
      _ < N + N := Nat.add_lt_add hN hN'
      _ = 2 * N := by ring
  omega

/-! ### The box of a solution -/

-- For `z < y`, `y ^ k ≤ y ^ (k + 1) - z ^ (k + 1)`.
private theorem pow_le_pow_sub_pow' {y z : ℕ} (hzy : z < y) (k : ℕ) :
    (y : ℤ) ^ k ≤ (y : ℤ) ^ (k + 1) - (z : ℤ) ^ (k + 1) :=
  pow_le_pow_sub_pow hzy k

/- **The box.** In a solution of `x ^ d - c = y ^ d - z ^ d` with `c` not a `d`-th power and
`|c| < x`, the bases satisfy `z < y` and `y ^ (d - 1) ≤ x ^ d - c`, so `y` and `z` lie in a box
of side `(x ^ d - c) ^ (1 / (d - 1))`. -/
private theorem lt_and_pow_le_of_solution {d : ℕ} (hd : 2 ≤ d) {c : ℤ}
    (hc : ∀ n : ℕ, (n : ℤ) ^ d ≠ c) {x y z : ℕ} (hx : c.natAbs < x)
    (h : (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d) :
    z < y ∧ (y : ℤ) ^ (d - 1) ≤ (x : ℤ) ^ d - c := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 + 1 := ⟨d - 2, by omega⟩
  have habs : (c : ℤ) ≤ c.natAbs ∧ -(c : ℤ) ≤ c.natAbs := by
    rw [← Int.abs_eq_natAbs]
    exact ⟨le_abs_self c, neg_le_abs c⟩
  have hxc : (c.natAbs : ℤ) < x := by exact_mod_cast hx
  have hx1 : (1 : ℤ) ≤ x := by omega
  have hxpow : (x : ℤ) ≤ (x : ℤ) ^ (k + 1 + 1) := by
    exact_mod_cast Nat.le_self_pow (by omega) x
  have hpos : 0 < (x : ℤ) ^ (k + 1 + 1) - c := by linarith
  have hzy : z < y := by
    by_contra hle
    push Not at hle
    have : (y : ℤ) ^ (k + 1 + 1) ≤ (z : ℤ) ^ (k + 1 + 1) :=
      pow_le_pow_left₀ (Int.natCast_nonneg y) (by exact_mod_cast hle) _
    linarith
  refine ⟨hzy, ?_⟩
  rw [h, show k + 1 + 1 - 1 = k + 1 by omega]
  exact pow_le_pow_sub_pow' hzy (k + 1)

/-! ### No line through two integer points of the surface -/

open Polynomial in
private theorem coeff_lin_pow (x a : ℤ) (n k : ℕ) :
    ((C x + C a * X : ℤ[X]) ^ n).coeff k =
      if k ≤ n then a ^ k * x ^ (n - k) * (n.choose k : ℤ) else 0 := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ m ∈ Finset.range (n + 1), (C a * X) ^ m * C x ^ (n - m) * (n.choose m : ℤ[X]) =
      C (a ^ m * x ^ (n - m) * (n.choose m : ℤ)) * X ^ m := by
    intro m _
    simp only [mul_pow, ← C_pow, map_mul, map_natCast]
    ring
  rw [Finset.sum_congr rfl fun m hm => by rw [hterm m hm, coeff_C_mul_X_pow]]
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) k]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private theorem abs_eq_of_pow_eq {u v : ℤ} (h : u ^ 24 = v ^ 24) : |u| = |v| := by
  have h' : |u| ^ 24 = |v| ^ 24 := by rw [Even.pow_abs ⟨12, rfl⟩, Even.pow_abs ⟨12, rfl⟩, h]
  exact (pow_left_inj₀ (abs_nonneg u) (abs_nonneg v) (by norm_num)).mp h'

-- Fermat's Last Theorem for exponent `4`, applied to `24`-th powers.
private theorem eq_zero_of_pow_add_pow {u v w : ℤ} (h : u ^ 24 + v ^ 24 = w ^ 24) :
    u = 0 ∨ v = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hu, hv⟩ := hne
  have e1 : ∀ r : ℤ, ((r.natAbs : ℤ) ^ 6) ^ 4 = r ^ 24 := fun r => by
    rw [Int.natCast_natAbs, ← pow_mul, Even.pow_abs ⟨12, rfl⟩]
  have hw : w ≠ 0 := by
    rintro rfl
    have : 0 < u ^ 24 := by positivity
    have : 0 ≤ v ^ 24 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    linarith
  apply fermatLastTheoremFour (u.natAbs ^ 6) (v.natAbs ^ 6) (w.natAbs ^ 6)
    (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hu)) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hv))
    (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hw))
  have : ((u.natAbs : ℤ) ^ 6) ^ 4 + ((v.natAbs : ℤ) ^ 6) ^ 4 = ((w.natAbs : ℤ) ^ 6) ^ 4 := by
    rw [e1, e1, e1, h]
  exact_mod_cast this

/- **No line on the surface through two integer points.** If every point `(x, y, z) + t (a, b, e)`,
`t ∈ ℤ`, of a line through an integer point with integer direction `(a, b, e) ≠ 0` satisfies
`x ^ 24 + z ^ 24 - y ^ 24 = c`, then `c` is the `24`-th power of a natural number. The proof
compares the coefficients of `t ^ 24` and `t ^ 23` and uses Fermat's Last Theorem for exponent
`4`. -/
private theorem exists_pow_eq_of_line {c x y z a b e : ℤ} (hv : a ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0)
    (h : ∀ t : ℤ, (x + t * a) ^ 24 + (z + t * e) ^ 24 - (y + t * b) ^ 24 = c) :
    ∃ n : ℕ, (n : ℤ) ^ 24 = c := by
  set P : Polynomial ℤ := (Polynomial.C x + Polynomial.C a * Polynomial.X) ^ 24 +
    (Polynomial.C z + Polynomial.C e * Polynomial.X) ^ 24 -
    (Polynomial.C y + Polynomial.C b * Polynomial.X) ^ 24 - Polynomial.C c with hPdef
  have hP : P = 0 := by
    refine Polynomial.funext fun t => ?_
    have := h t
    simp only [hPdef, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
    rw [mul_comm a t, mul_comm e t, mul_comm b t]
    linarith
  have key : ∀ k, P.coeff k =
      (if k ≤ 24 then a ^ k * x ^ (24 - k) * (Nat.choose 24 k : ℤ) else 0) +
      (if k ≤ 24 then e ^ k * z ^ (24 - k) * (Nat.choose 24 k : ℤ) else 0) -
      (if k ≤ 24 then b ^ k * y ^ (24 - k) * (Nat.choose 24 k : ℤ) else 0) -
      (if k = 0 then c else 0) := by
    intro k
    simp only [hPdef, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_lin_pow,
      Polynomial.coeff_C]
  have h24 : a ^ 24 + e ^ 24 = b ^ 24 := by
    have := key 24
    rw [hP, Polynomial.coeff_zero] at this
    simp only [le_refl, ite_true, Nat.sub_self, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, OfNat.ofNat_ne_zero, ite_false, sub_zero] at this
    linarith
  have h23 : a ^ 23 * x + e ^ 23 * z = b ^ 23 * y := by
    have := key 23
    rw [hP, Polynomial.coeff_zero] at this
    have hc : Nat.choose 24 23 = 24 := by decide
    simp only [show (23 : ℕ) ≤ 24 by norm_num, ite_true, show 24 - 23 = 1 by norm_num, pow_one,
      hc, show (23 : ℕ) ≠ 0 by norm_num, ite_false, sub_zero] at this
    push_cast at this
    linarith
  have h0 := h 0
  simp only [zero_mul, add_zero] at h0
  rcases eq_zero_of_pow_add_pow h24 with ha | he
  · subst ha
    have he : e ≠ 0 := by
      rintro rfl
      have : b ^ 24 = 0 := by simpa using h24.symm
      have hb : b = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
      simp [hb] at hv
    have hab := abs_eq_of_pow_eq (show e ^ 24 = b ^ 24 by simpa using h24)
    have hzy : z ^ 24 = y ^ 24 := by
      rcases abs_eq_abs.mp hab with hb | hb
      · subst hb
        have : e ^ 23 * (z - y) = 0 := by linear_combination h23
        rw [mul_eq_zero, sub_eq_zero] at this
        rcases this with h1 | h1
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) he
        · rw [h1]
      · have hb' : b = -e := by linarith
        subst hb'
        have : e ^ 23 * (z + y) = 0 := by linear_combination h23
        rw [mul_eq_zero] at this
        rcases this with h1 | h1
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) he
        · rw [show z = -y by linarith, Even.neg_pow ⟨12, rfl⟩]
    refine ⟨x.natAbs, ?_⟩
    rw [Int.natCast_natAbs, Even.pow_abs (by decide : Even 24)]
    linarith
  · subst he
    have ha : a ≠ 0 := by
      rintro rfl
      have : b ^ 24 = 0 := by simpa using h24.symm
      have hb : b = 0 := pow_eq_zero_iff (by norm_num) |>.mp this
      simp [hb] at hv
    have hab := abs_eq_of_pow_eq (show a ^ 24 = b ^ 24 by simpa using h24)
    have hxy : x ^ 24 = y ^ 24 := by
      rcases abs_eq_abs.mp hab with hb | hb
      · subst hb
        have : a ^ 23 * (x - y) = 0 := by linear_combination h23
        rw [mul_eq_zero, sub_eq_zero] at this
        rcases this with h1 | h1
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) ha
        · rw [h1]
      · have hb' : b = -a := by linarith
        subst hb'
        have : a ^ 23 * (x + y) = 0 := by linear_combination h23
        rw [mul_eq_zero] at this
        rcases this with h1 | h1
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h1) ha
        · rw [show x = -y by linarith, Even.neg_pow ⟨12, rfl⟩]
    refine ⟨z.natAbs, ?_⟩
    rw [Int.natCast_natAbs, Even.pow_abs (by decide : Even 24)]
    linarith

/-! ### Lines on the surface, exponent `4 * m` -/

private theorem abs_eq_of_pow_eq_four_mul {m : ℕ} (hm : 0 < m) {u v : ℤ}
    (h : u ^ (4 * m) = v ^ (4 * m)) : |u| = |v| := by
  have he : Even (4 * m) := ⟨2 * m, by ring⟩
  have h' : |u| ^ (4 * m) = |v| ^ (4 * m) := by rw [Even.pow_abs he, Even.pow_abs he, h]
  exact (pow_left_inj₀ (abs_nonneg u) (abs_nonneg v) (by omega)).mp h'

-- Fermat's Last Theorem for exponent `4`, applied to `4 * m`-th powers.
private theorem eq_zero_of_pow_add_pow_four_mul {m : ℕ} (hm : 0 < m) {u v w : ℤ}
    (h : u ^ (4 * m) + v ^ (4 * m) = w ^ (4 * m)) : u = 0 ∨ v = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨hu, hv⟩ := hne
  have he : Even (4 * m) := ⟨2 * m, by ring⟩
  have e1 : ∀ r : ℤ, ((r.natAbs : ℤ) ^ m) ^ 4 = r ^ (4 * m) := fun r => by
    rw [Int.natCast_natAbs, ← pow_mul, mul_comm m 4, Even.pow_abs he]
  have hw : w ≠ 0 := by
    rintro rfl
    have h1 : 0 < u ^ (4 * m) := he.pow_pos hu
    have h2 : 0 ≤ v ^ (4 * m) := he.pow_nonneg v
    rw [zero_pow (by omega)] at h
    linarith
  apply fermatLastTheoremFour (u.natAbs ^ m) (v.natAbs ^ m) (w.natAbs ^ m)
    (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hu)) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hv))
    (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hw))
  have : ((u.natAbs : ℤ) ^ m) ^ 4 + ((v.natAbs : ℤ) ^ m) ^ 4 = ((w.natAbs : ℤ) ^ m) ^ 4 := by
    rw [e1, e1, e1, h]
  exact_mod_cast this

-- One case of the line lemma: `a = 0`, so `e` and `b` agree up to sign and `z = ± y`.
private theorem pow_eq_of_line_case {d : ℕ} (hd : Even d) (hd1 : Odd (d - 1))
    {y z b e : ℤ} (he : e ≠ 0) (hab : |e| = |b|)
    (h23 : e ^ (d - 1) * z = b ^ (d - 1) * y) : z ^ d = y ^ d := by
  have hpow : e ^ (d - 1) ≠ 0 := pow_ne_zero _ he
  rcases abs_eq_abs.mp hab with hb | hb
  · subst hb
    have : e ^ (d - 1) * (z - y) = 0 := by linear_combination h23
    rw [mul_eq_zero, sub_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd h1 hpow
    · rw [h1]
  · have hb' : b = -e := by linarith
    subst hb'
    have hneg : (-e) ^ (d - 1) = -e ^ (d - 1) := Odd.neg_pow hd1 e
    rw [hneg] at h23
    have : e ^ (d - 1) * (z + y) = 0 := by linear_combination h23
    rw [mul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd h1 hpow
    · rw [show z = -y by linarith, Even.neg_pow hd]

/- **No line on the surface through two integer points, exponent `4 * m`.** If every point
`(x, y, z) + t (a, b, e)`, `t ∈ ℤ`, with `(a, b, e) ≠ 0` satisfies
`x ^ (4 m) + z ^ (4 m) - y ^ (4 m) = c`, then `c` is the `4 m`-th power of a natural number. -/
private theorem exists_pow_eq_of_line_four_mul {m : ℕ} (hm : 0 < m) {c x y z a b e : ℤ}
    (hv : a ≠ 0 ∨ b ≠ 0 ∨ e ≠ 0)
    (h : ∀ t : ℤ, (x + t * a) ^ (4 * m) + (z + t * e) ^ (4 * m) - (y + t * b) ^ (4 * m) = c) :
    ∃ n : ℕ, (n : ℤ) ^ (4 * m) = c := by
  set d := 4 * m with hdd
  have hd0 : d ≠ 0 := by omega
  have hd2 : 2 ≤ d := by omega
  have hd1 : d - 1 ≠ 0 := by omega
  have hev : Even d := ⟨2 * m, by omega⟩
  have hodd : Odd (d - 1) := ⟨2 * m - 1, by omega⟩
  set P : Polynomial ℤ := (Polynomial.C x + Polynomial.C a * Polynomial.X) ^ d +
    (Polynomial.C z + Polynomial.C e * Polynomial.X) ^ d -
    (Polynomial.C y + Polynomial.C b * Polynomial.X) ^ d - Polynomial.C c with hPdef
  have hP : P = 0 := by
    refine Polynomial.funext fun t => ?_
    have := h t
    simp only [hPdef, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero]
    rw [mul_comm a t, mul_comm e t, mul_comm b t]
    linarith
  have key : ∀ k, P.coeff k =
      (if k ≤ d then a ^ k * x ^ (d - k) * (Nat.choose d k : ℤ) else 0) +
      (if k ≤ d then e ^ k * z ^ (d - k) * (Nat.choose d k : ℤ) else 0) -
      (if k ≤ d then b ^ k * y ^ (d - k) * (Nat.choose d k : ℤ) else 0) -
      (if k = 0 then c else 0) := by
    intro k
    simp only [hPdef, Polynomial.coeff_sub, Polynomial.coeff_add, coeff_lin_pow,
      Polynomial.coeff_C]
  have htop : a ^ d + e ^ d = b ^ d := by
    have := key d
    rw [hP, Polynomial.coeff_zero, ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_left le_rfl,
      ite_eq_right hd0, Nat.sub_self, Nat.choose_self] at this
    simp only [pow_zero, mul_one, Nat.cast_one] at this
    linarith
  have hnext : a ^ (d - 1) * x + e ^ (d - 1) * z = b ^ (d - 1) * y := by
    have := key (d - 1)
    have hle : d - 1 ≤ d := Nat.sub_le d 1
    have hch : Nat.choose d (d - 1) = d := by
      rw [← Nat.choose_symm hle, Nat.sub_sub_self (by omega : 1 ≤ d), Nat.choose_one_right]
    rw [hP, Polynomial.coeff_zero, ite_eq_left hle, ite_eq_left hle, ite_eq_left hle,
      ite_eq_right hd1, Nat.sub_sub_self (by omega : 1 ≤ d), hch] at this
    have hdz : (d : ℤ) ≠ 0 := by exact_mod_cast hd0
    have h2 : (a ^ (d - 1) * x + e ^ (d - 1) * z - b ^ (d - 1) * y) * (d : ℤ) = 0 := by
      linear_combination -this
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · exact absurd h3 hdz
  have h0 := h 0
  simp only [zero_mul, add_zero] at h0
  rcases eq_zero_of_pow_add_pow_four_mul hm htop with ha | he
  · subst ha
    rw [zero_pow hd0, zero_add] at htop
    rw [zero_pow hd1, zero_mul, zero_add] at hnext
    have he : e ≠ 0 := by
      rintro rfl
      have hb : b = 0 := pow_eq_zero_iff hd0 |>.mp (by rw [← htop, zero_pow hd0])
      simp [hb] at hv
    have hzy := pow_eq_of_line_case hev hodd he (abs_eq_of_pow_eq_four_mul hm htop) hnext
    refine ⟨x.natAbs, ?_⟩
    rw [Int.natCast_natAbs, Even.pow_abs hev]
    linarith
  · subst he
    rw [zero_pow hd0, add_zero] at htop
    rw [zero_pow hd1, zero_mul, add_zero] at hnext
    have ha : a ≠ 0 := by
      rintro rfl
      have hb : b = 0 := pow_eq_zero_iff hd0 |>.mp (by rw [← htop, zero_pow hd0])
      simp [hb] at hv
    have hxy := pow_eq_of_line_case hev hodd ha (abs_eq_of_pow_eq_four_mul hm htop) hnext
    refine ⟨z.natAbs, ?_⟩
    rw [Int.natCast_natAbs, Even.pow_abs hev]
    linarith

/-! ### Irreducibility of `X ^ (2 ^ n) - a` -/

open Polynomial in
/- **`X ^ (2 ^ n) - a` is irreducible** over a field in which neither `a` nor `-a` is a square.
The proof follows Mathlib's `irreducible_X_pow_sub_C_of_odd`: adjoin a square root `r` of `a`; the
norm of `r` and of `-r` is `-a`, so neither is a square, and induction applies. -/
private theorem irreducible_X_pow_two_pow_sub_C {K : Type*} [Field K] (n : ℕ) {a : K}
    (ha : ∀ b : K, b ^ 2 ≠ a) (hna : ∀ b : K, b ^ 2 ≠ -a) :
    Irreducible (X ^ (2 ^ n) - C a) := by
  induction n generalizing K a with
  | zero => simpa using irreducible_X_sub_C a
  | succ n IH =>
    have irred : Irreducible (X ^ 2 - C a) := irreducible_X_pow_sub_C_of_prime Nat.prime_two ha
    rw [pow_succ]
    apply irreducible_X_pow_mul_sub_C irred
    have := Fact.mk irred
    have hfin : Module.finrank K (AdjoinRoot (X ^ 2 - C a)) = 2 := by
      rw [(AdjoinRoot.powerBasis irred.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
        natDegree_X_pow_sub_C]
    have hnr : Algebra.norm K (AdjoinRoot.root (X ^ 2 - C a)) = -a := by
      rw [norm_root_X_pow_sub_C two_ne_zero]
      ring
    apply IH
    · intro b hb
      apply hna (Algebra.norm K b)
      rw [← map_pow, hb, hnr]
    · intro b hb
      apply hna (Algebra.norm K b)
      have hneg : -AdjoinRoot.root (X ^ 2 - C a) =
          algebraMap K (AdjoinRoot (X ^ 2 - C a)) (-1) * AdjoinRoot.root (X ^ 2 - C a) := by
        rw [map_neg, map_one, neg_one_mul]
      rw [← map_pow, hb, hneg, map_mul, Algebra.norm_algebraMap, hfin, hnr]
      ring

/-! ### The resultant with the surface polynomial is nonzero -/

/- Evaluation of `ℤ[x][z]` (polynomials in `z` over `ℤ[x]`) at `(x₀, z₀)`. -/
private noncomputable def ev2 (x₀ z₀ : ℤ) : Polynomial (Polynomial ℤ) →+* ℤ :=
  (Polynomial.evalRingHom z₀).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x₀))

private theorem ev2_apply (x₀ z₀ : ℤ) (g : Polynomial (Polynomial ℤ)) :
    ev2 x₀ z₀ g = (g.map (Polynomial.evalRingHom x₀)).eval z₀ := rfl

/- `z ^ d + x ^ d - c` in `ℤ[x][z]`. -/
private noncomputable def surfA (d : ℕ) (c : ℤ) : Polynomial (Polynomial ℤ) :=
  Polynomial.X ^ d + Polynomial.C (Polynomial.X ^ d - Polynomial.C c)

/- The surface polynomial `y ^ d - (x ^ d + z ^ d - c)`, a polynomial in `y` over `ℤ[x][z]`. -/
private noncomputable def surfF (d : ℕ) (c : ℤ) : Polynomial (Polynomial (Polynomial ℤ)) :=
  Polynomial.X ^ d - Polynomial.C (surfA d c)

private theorem ev2_surfA (d : ℕ) (c x₀ z₀ : ℤ) : ev2 x₀ z₀ (surfA d c) = z₀ ^ d + x₀ ^ d - c := by
  simp [ev2_apply, surfA]
  ring

-- An integer strictly between consecutive squares is not a square.
private theorem sq_ne_of_between {w t m : ℤ} (ht : t ≠ 0) (htw : |t| < w) :
    m ^ 2 ≠ w ^ 2 + t := by
  intro h
  have hw : 0 < w := lt_of_le_of_lt (abs_nonneg t) htw
  have hm : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
  have habs := abs_lt.mp htw
  rcases lt_or_gt_of_ne ht with htn | htp
  · -- `(w - 1) ^ 2 < m ^ 2 < w ^ 2`
    have h1 : |m| < w := by
      by_contra hle
      push Not at hle
      nlinarith [abs_nonneg m]
    have h2 : w - 1 < |m| := by
      by_contra hle
      push Not at hle
      have : |m| ^ 2 ≤ (w - 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg m) hle 2
      nlinarith
    omega
  · -- `w ^ 2 < m ^ 2 < (w + 1) ^ 2`
    have h1 : w < |m| := by
      by_contra hle
      push Not at hle
      have : |m| ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (abs_nonneg m) hle 2
      nlinarith
    have h2 : |m| < w + 1 := by
      by_contra hle
      push Not at hle
      have : (w + 1) ^ 2 ≤ |m| ^ 2 := pow_le_pow_left₀ (by linarith) hle 2
      nlinarith
    omega

open Polynomial in
-- For `0 < |x₀ ^ (2 ^ n) - c| < z₀ ^ (2 ^ (n - 1))`, the polynomial `Y ^ (2 ^ n) - a₀` is
-- irreducible over `ℚ`.
private theorem irreducible_spec {n : ℕ} (hn : 1 ≤ n) {c x₀ z₀ : ℤ} (ht : x₀ ^ (2 ^ n) - c ≠ 0)
    (htw : |x₀ ^ (2 ^ n) - c| < z₀ ^ (2 ^ (n - 1))) :
    Irreducible ((X : ℚ[X]) ^ (2 ^ n) - C ((z₀ ^ (2 ^ n) + x₀ ^ (2 ^ n) - c : ℤ) : ℚ)) := by
  have h2n : (2 : ℕ) ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hw : (z₀ ^ (2 ^ (n - 1))) ^ 2 + (x₀ ^ (2 ^ n) - c) = z₀ ^ (2 ^ n) + x₀ ^ (2 ^ n) - c := by
    rw [← pow_mul, ← h2n]
    ring
  have hpos : 0 < z₀ ^ (2 ^ n) + x₀ ^ (2 ^ n) - c := by
    have := (abs_lt.mp htw).1
    have h0 : 0 ≤ z₀ ^ (2 ^ (n - 1)) := lt_of_le_of_lt (abs_nonneg _) htw |>.le
    nlinarith
  apply irreducible_X_pow_two_pow_sub_C (K := ℚ) n
  · intro b hb
    have hsq : IsSquare ((z₀ ^ (2 ^ n) + x₀ ^ (2 ^ n) - c : ℤ) : ℚ) := ⟨b, by rw [← hb]; ring⟩
    obtain ⟨m, hm⟩ := Rat.isSquare_intCast_iff.mp hsq
    exact sq_ne_of_between ht htw (m := m) (by rw [hw, hm]; ring)
  · intro b hb
    have h1 : (0 : ℚ) ≤ b ^ 2 := sq_nonneg b
    have h2 : (0 : ℚ) < ((z₀ ^ (2 ^ n) + x₀ ^ (2 ^ n) - c : ℤ) : ℚ) := by exact_mod_cast hpos
    linarith

open Polynomial in
-- After specialization, the resultant forces the specialized polynomial to vanish.
private theorem map_eq_zero_of_resultant {n : ℕ} (hn : 1 ≤ n) {c : ℤ}
    (hc : ∀ m : ℕ, (m : ℤ) ^ (2 ^ n) ≠ c)
    {G : Polynomial (Polynomial (Polynomial ℤ))} (hdeg : G.natDegree < 2 ^ n)
    (hres : resultant (surfF (2 ^ n) c) G = 0) {x₀ z₀ : ℤ}
    (htw : |x₀ ^ (2 ^ n) - c| < z₀ ^ (2 ^ (n - 1))) :
    G.map (ev2 x₀ z₀) = 0 := by
  set d := 2 ^ n with hd
  have hd0 : d ≠ 0 := by positivity
  have hev : Even d := by
    rw [hd]
    exact (Nat.even_pow' (by omega)).mpr even_two
  set φ := ev2 x₀ z₀
  have ht : x₀ ^ d - c ≠ 0 := by
    intro h
    apply hc x₀.natAbs
    rw [Int.natCast_natAbs, Even.pow_abs hev]
    linarith
  have hF : (surfF d c).map φ = X ^ d - C (z₀ ^ d + x₀ ^ d - c) := by
    simp only [surfF, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rw [ev2_surfA]
  have hFdeg : (surfF d c).natDegree = d := by
    rw [surfF, natDegree_X_pow_sub_C]
  have hgdeg : (G.map φ).natDegree ≤ G.natDegree := natDegree_map_le
  obtain ⟨k, hk⟩ : ∃ k, G.natDegree = (G.map φ).natDegree + k :=
    ⟨G.natDegree - (G.map φ).natDegree, by omega⟩
  have hres' : resultant (surfF d c) G d G.natDegree = 0 := by
    have h := hres
    rwa [hFdeg] at h
  have h1 : resultant (X ^ d - C (z₀ ^ d + x₀ ^ d - c)) (G.map φ) d G.natDegree = 0 := by
    rw [← hF, resultant_map_map, hres', map_zero]
  rw [hk, resultant_add_right_deg _ _ _ _ _ le_rfl] at h1
  have hmonic : (X ^ d - C (z₀ ^ d + x₀ ^ d - c) : ℤ[X]).coeff d = 1 := by
    have hm := monic_X_pow_sub_C (z₀ ^ d + x₀ ^ d - c) hd0
    have hdd := natDegree_X_pow_sub_C (n := d) (z₀ ^ d + x₀ ^ d - c)
    rw [Monic, leadingCoeff, hdd] at hm
    exact hm
  rw [hmonic, one_pow, one_mul] at h1
  set ψ := Int.castRingHom ℚ
  have h2 : resultant ((X ^ d - C (z₀ ^ d + x₀ ^ d - c) : ℤ[X]).map ψ) ((G.map φ).map ψ) d
      (G.map φ).natDegree = 0 := by
    rw [resultant_map_map, h1, map_zero]
  have hfq : ((X ^ d - C (z₀ ^ d + x₀ ^ d - c) : ℤ[X]).map ψ) =
      (X : ℚ[X]) ^ d - C ((z₀ ^ d + x₀ ^ d - c : ℤ) : ℚ) := by
    simp [ψ]
  rw [hfq] at h2
  have hinj : Function.Injective ψ := RingHom.injective_int ψ
  have hgq : ((G.map φ).map ψ).natDegree = (G.map φ).natDegree :=
    natDegree_map_eq_of_injective hinj _
  have hfdeg : ((X : ℚ[X]) ^ d - C ((z₀ ^ d + x₀ ^ d - c : ℤ) : ℚ)).natDegree = d :=
    natDegree_X_pow_sub_C _
  have hres2 : resultant ((X : ℚ[X]) ^ d - C ((z₀ ^ d + x₀ ^ d - c : ℤ) : ℚ))
      ((G.map φ).map ψ) = 0 := by
    rw [hfdeg, hgq]
    exact h2
  have hirr := irreducible_spec hn ht htw
  have hncop := (resultant_eq_zero_iff.mp hres2).2
  have hdvd := (hirr.dvd_iff_not_isCoprime).mpr hncop
  have hlt : ((G.map φ).map ψ).natDegree < ((X : ℚ[X]) ^ d -
      C ((z₀ ^ d + x₀ ^ d - c : ℤ) : ℚ)).natDegree := by
    rw [hfdeg, hgq]
    omega
  have hzero := eq_zero_of_dvd_of_natDegree_lt hdvd hlt
  exact (Polynomial.map_injective ψ hinj) (by rw [hzero, Polynomial.map_zero])

open Polynomial in
/- **The resultant with the surface polynomial is nonzero.** Let `d = 2 ^ n` with `n ≥ 1`, let
`c` be an integer that is not the `d`-th power of a natural number, and let `G` be a nonzero
polynomial in `y` over `ℤ[x][z]` of degree less than `d`. Then the resultant in `y` of
`y ^ d - (x ^ d + z ^ d - c)` and `G` is a nonzero element of `ℤ[x][z]`. -/
private theorem resultant_surfF_ne_zero {n : ℕ} (hn : 1 ≤ n) {c : ℤ}
    (hc : ∀ m : ℕ, (m : ℤ) ^ (2 ^ n) ≠ c)
    {G : Polynomial (Polynomial (Polynomial ℤ))} (hG : G ≠ 0) (hdeg : G.natDegree < 2 ^ n) :
    resultant (surfF (2 ^ n) c) G ≠ 0 := by
  intro hres
  apply hG
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i => ?_)
  rw [Polynomial.coeff_zero]
  set gi := G.coeff i
  have hgi : ∀ x₀ z₀ : ℤ, |x₀ ^ (2 ^ n) - c| < z₀ ^ (2 ^ (n - 1)) → ev2 x₀ z₀ gi = 0 := by
    intro x₀ z₀ htw
    have := congrArg (fun q => q.coeff i) (map_eq_zero_of_resultant hn hc hdeg hres htw)
    simpa [Polynomial.coeff_map] using this
  refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
  rw [Polynomial.coeff_zero]
  refine Polynomial.funext fun x₀ => ?_
  rw [Polynomial.eval_zero]
  have hroots : gi.map (Polynomial.evalRingHom x₀) = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.Ici_infinite (|x₀ ^ (2 ^ n) - c| + 1))
    intro z₀ hz₀
    rw [Set.mem_Ici] at hz₀
    have h1 : (1 : ℤ) ≤ z₀ := by linarith [abs_nonneg (x₀ ^ (2 ^ n) - c)]
    have h2 : z₀ ≤ z₀ ^ (2 ^ (n - 1)) := le_self_pow₀ h1 (by positivity)
    exact hgi x₀ z₀ (by linarith)
  have := congrArg (fun q => q.coeff j) hroots
  simpa [Polynomial.coeff_map] using this

/-! ### Collinearity of points of a plane curve in a residue class -/

private theorem eval_map_evalRingHom (R : Polynomial (Polynomial ℤ)) (w v : ℤ) :
    (R.map (Polynomial.evalRingHom w)).eval v = (R.eval (Polynomial.C v)).eval w := by
  induction R using Polynomial.induction_on' with
  | add f g hf hg => simp [Polynomial.eval_add, hf, hg]
  | monomial n q => simp [Polynomial.eval_monomial]

/- **Taylor expansion to first order.** The value of `R` at `(u + a, v + b)` is its value at
`(u, v)` plus the two first-order terms plus integer multiples of `a ^ 2`, `a b` and `b ^ 2`. -/
private theorem ev2_taylor (R : Polynomial (Polynomial ℤ)) (u v a b : ℤ) :
    ∃ k₁ k₂ k₃ : ℤ, ev2 (u + a) (v + b) R = ev2 u v R +
      (R.eval (Polynomial.C v)).derivative.eval u * a +
      ev2 u v (Polynomial.derivative R) * b + (k₁ * b ^ 2 + k₂ * a * b + k₃ * a ^ 2) := by
  obtain ⟨k₁, hk₁⟩ := Polynomial.binomExpansion (R.map (Polynomial.evalRingHom (u + a))) v b
  set S := (Polynomial.derivative R).eval (Polynomial.C v)
  obtain ⟨k₂, hk₂⟩ := Polynomial.sub_dvd_eval_sub (u + a) u S
  obtain ⟨k₃, hk₃⟩ := Polynomial.binomExpansion (R.eval (Polynomial.C v)) u a
  refine ⟨k₁, k₂, k₃, ?_⟩
  simp only [ev2_apply] at *
  rw [hk₁, Polynomial.derivative_map, eval_map_evalRingHom, eval_map_evalRingHom,
    eval_map_evalRingHom, eval_map_evalRingHom, hk₃]
  have hS : S.eval (u + a) = S.eval u + (u + a - u) * k₂ := by linarith
  rw [hS]
  ring

/- **Collinearity modulo `p ^ 3`.** Let `R(u, v)` vanish at three integer points that agree modulo
a prime `p`, and let `∂R/∂v` at the first point be prime to `p`. Then the area determinant of the
three points is divisible by `p ^ 3`. -/
private theorem collinear_dvd {p : ℕ} (hp : p.Prime) (R : Polynomial (Polynomial ℤ))
    {u₁ v₁ u₂ v₂ u₃ v₃ : ℤ} (h1 : ev2 u₁ v₁ R = 0) (h2 : ev2 u₂ v₂ R = 0)
    (h3 : ev2 u₃ v₃ R = 0) (hu₂ : (p : ℤ) ∣ u₂ - u₁) (hv₂ : (p : ℤ) ∣ v₂ - v₁)
    (hu₃ : (p : ℤ) ∣ u₃ - u₁) (hv₃ : (p : ℤ) ∣ v₃ - v₁)
    (hr : ¬ (p : ℤ) ∣ ev2 u₁ v₁ (Polynomial.derivative R)) :
    (p : ℤ) ^ 3 ∣ (u₂ - u₁) * (v₃ - v₁) - (u₃ - u₁) * (v₂ - v₁) := by
  set q := (R.eval (Polynomial.C v₁)).derivative.eval u₁
  set r := ev2 u₁ v₁ (Polynomial.derivative R)
  -- the first-order relation at each point, with a remainder divisible by `p ^ 2`
  have rel : ∀ u v : ℤ, ev2 u v R = 0 → (p : ℤ) ∣ u - u₁ → (p : ℤ) ∣ v - v₁ →
      ∃ E : ℤ, (p : ℤ) ^ 2 ∣ E ∧ r * (v - v₁) = -q * (u - u₁) - E := by
    intro u v hR hu hv
    obtain ⟨k₁, k₂, k₃, hk⟩ := ev2_taylor R u₁ v₁ (u - u₁) (v - v₁)
    rw [show u₁ + (u - u₁) = u by ring, show v₁ + (v - v₁) = v by ring, hR, h1] at hk
    refine ⟨k₁ * (v - v₁) ^ 2 + k₂ * (u - u₁) * (v - v₁) + k₃ * (u - u₁) ^ 2, ?_, by linarith⟩
    obtain ⟨s, hs⟩ := hu
    obtain ⟨t, ht⟩ := hv
    exact ⟨k₁ * t ^ 2 + k₂ * s * t + k₃ * s ^ 2, by rw [hs, ht]; ring⟩
  obtain ⟨E₂, hE₂, hr₂⟩ := rel u₂ v₂ h2 hu₂ hv₂
  obtain ⟨E₃, hE₃, hr₃⟩ := rel u₃ v₃ h3 hu₃ hv₃
  have key : r * ((u₂ - u₁) * (v₃ - v₁) - (u₃ - u₁) * (v₂ - v₁)) =
      (u₃ - u₁) * E₂ - (u₂ - u₁) * E₃ := by
    linear_combination (u₂ - u₁) * hr₃ - (u₃ - u₁) * hr₂
  have hdvd : (p : ℤ) ^ 3 ∣ r * ((u₂ - u₁) * (v₃ - v₁) - (u₃ - u₁) * (v₂ - v₁)) := by
    rw [key, show (3 : ℕ) = 1 + 2 by norm_num, pow_add, pow_one]
    exact dvd_sub (mul_dvd_mul hu₃ hE₂) (mul_dvd_mul hu₂ hE₃)
  have hcop : IsCoprime ((p : ℤ) ^ 3) r := by
    apply IsCoprime.pow_left
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact (Prime.coprime_iff_not_dvd hpz).mpr hr
  exact hcop.dvd_of_dvd_mul_left hdvd

/- **Collinearity.** If moreover the area determinant is smaller than `p ^ 3` in absolute value
(for instance, the points lie in a box `|u| ≤ U`, `|v| ≤ V` with `8 U V < p ^ 3`), the three points
are collinear. -/
private theorem collinear_of_lt {p : ℕ} (hp : p.Prime) (R : Polynomial (Polynomial ℤ))
    {u₁ v₁ u₂ v₂ u₃ v₃ : ℤ} (h1 : ev2 u₁ v₁ R = 0) (h2 : ev2 u₂ v₂ R = 0)
    (h3 : ev2 u₃ v₃ R = 0) (hu₂ : (p : ℤ) ∣ u₂ - u₁) (hv₂ : (p : ℤ) ∣ v₂ - v₁)
    (hu₃ : (p : ℤ) ∣ u₃ - u₁) (hv₃ : (p : ℤ) ∣ v₃ - v₁)
    (hr : ¬ (p : ℤ) ∣ ev2 u₁ v₁ (Polynomial.derivative R))
    (hlt : |(u₂ - u₁) * (v₃ - v₁) - (u₃ - u₁) * (v₂ - v₁)| < (p : ℤ) ^ 3) :
    (u₂ - u₁) * (v₃ - v₁) - (u₃ - u₁) * (v₂ - v₁) = 0 :=
  Int.eq_zero_of_abs_lt_dvd (collinear_dvd hp R h1 h2 h3 hu₂ hv₂ hu₃ hv₃ hr) hlt

/-! ### Lower bound for the weights of distinct exponent pairs -/

-- The pairs with weight at most `t` number `∑ n ≤ t, (n + 1)`.
private theorem card_le_sum_of_weight_le {s : ℕ} (μ : Fin s → ℕ × ℕ) (hμ : Function.Injective μ)
    (t : ℕ) :
    (Finset.univ.filter fun i => (μ i).1 + (μ i).2 ≤ t).card ≤
      ∑ n ∈ Finset.range (t + 1), (n + 1) := by
  classical
  have hsig : ((Finset.range (t + 1)).sigma fun n => Finset.antidiagonal n).card =
      ∑ n ∈ Finset.range (t + 1), (n + 1) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun n _ => Finset.Nat.card_antidiagonal n
  rw [← hsig]
  refine Finset.card_le_card_of_injOn (fun i => ⟨(μ i).1 + (μ i).2, μ i⟩) ?_ ?_
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter] at hi
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨Nat.lt_succ_of_le hi.2, rfl⟩
  · intro i _ j _ hij
    simp only [Sigma.mk.injEq] at hij
    exact hμ (eq_of_heq hij.2)

private theorem two_mul_sum_range_succ (m : ℕ) :
    2 * ∑ n ∈ Finset.range m, (n + 1) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private theorem sum_sum_range_succ (τ : ℕ) :
    6 * ∑ t ∈ Finset.range τ, ∑ n ∈ Finset.range (t + 1), (n + 1) = τ * (τ + 1) * (τ + 2) := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h6 : 6 * ∑ n ∈ Finset.range (τ + 1), (n + 1) = 3 * ((τ + 1) * (τ + 2)) := by
      rw [← two_mul_sum_range_succ (τ + 1)]
      ring
    rw [h6]
    ring

/- **Weights of distinct exponent pairs.** For `s` distinct pairs `μ i ∈ ℕ × ℕ` and every `τ`,
`6 ∑ (μ i).1 + (μ i).2 ≥ 6 τ s - τ (τ + 1) (τ + 2)`. -/
private theorem sum_weight_ge {s : ℕ} (μ : Fin s → ℕ × ℕ) (hμ : Function.Injective μ) (τ : ℕ) :
    6 * (τ : ℤ) * s - (τ * (τ + 1) * (τ + 2) : ℕ) ≤
      6 * ∑ i, (((μ i).1 + (μ i).2 : ℕ) : ℤ) := by
  classical
  set w : Fin s → ℕ := fun i => (μ i).1 + (μ i).2
  -- `w i ≥ ∑_{t < τ} [t + 1 ≤ w i]`
  have h1 : ∀ i, (∑ t ∈ Finset.range τ, if t + 1 ≤ w i then (1 : ℤ) else 0) ≤ (w i : ℤ) := by
    intro i
    have : (∑ t ∈ Finset.range τ, if t + 1 ≤ w i then (1 : ℤ) else 0) =
        ((Finset.range τ).filter fun t => t + 1 ≤ w i).card := by
      rw [Finset.sum_boole]
    rw [this]
    have hsub : ((Finset.range τ).filter fun t => t + 1 ≤ w i) ⊆ Finset.range (w i) := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
      omega
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range _).le
  -- swap the sums
  have h2 : ∑ i, (∑ t ∈ Finset.range τ, if t + 1 ≤ w i then (1 : ℤ) else 0) =
      ∑ t ∈ Finset.range τ, ((Finset.univ.filter fun i => t + 1 ≤ w i).card : ℤ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => by rw [Finset.sum_boole]
  -- each count is at least `s - ∑_{n ≤ t} (n + 1)`
  have h3 : ∀ t, (s : ℤ) - (∑ n ∈ Finset.range (t + 1), (n + 1) : ℕ) ≤
      ((Finset.univ.filter fun i => t + 1 ≤ w i).card : ℤ) := by
    intro t
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin s => t + 1 ≤ w i)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have hneg : (Finset.univ.filter fun i : Fin s => ¬ (t + 1 ≤ w i)) =
        Finset.univ.filter fun i => (μ i).1 + (μ i).2 ≤ t := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
      omega
    have hle := card_le_sum_of_weight_le μ hμ t
    rw [← hneg] at hle
    have : (s : ℤ) = ((Finset.univ.filter fun i : Fin s => t + 1 ≤ w i).card : ℤ) +
        ((Finset.univ.filter fun i : Fin s => ¬ (t + 1 ≤ w i)).card : ℤ) := by
      exact_mod_cast hc.symm
    have hle' : ((Finset.univ.filter fun i : Fin s => ¬ (t + 1 ≤ w i)).card : ℤ) ≤
        ((∑ n ∈ Finset.range (t + 1), (n + 1) : ℕ) : ℤ) := by exact_mod_cast hle
    linarith
  have h4 : ∑ t ∈ Finset.range τ, ((s : ℤ) - (∑ n ∈ Finset.range (t + 1), (n + 1) : ℕ)) ≤
      ∑ i, (w i : ℤ) := by
    calc _ ≤ ∑ t ∈ Finset.range τ, ((Finset.univ.filter fun i => t + 1 ≤ w i).card : ℤ) :=
          Finset.sum_le_sum fun t _ => h3 t
      _ = _ := h2.symm
      _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
  have h5 : (6 : ℤ) * ∑ t ∈ Finset.range τ, ((s : ℤ) - (∑ n ∈ Finset.range (t + 1), (n + 1) : ℕ)) =
      6 * (τ : ℤ) * s - (τ * (τ + 1) * (τ + 2) : ℕ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← sum_sum_range_succ τ]
    push_cast
    ring
  have : ∑ i, (((μ i).1 + (μ i).2 : ℕ) : ℤ) = ∑ i, (w i : ℤ) := rfl
  rw [this]
  linarith

/-! ### Divisibility of a determinant from an expansion of its rows -/

/- **Divisibility of a determinant.** Let the rows of an `s × s` integer matrix be
`M i = ∑ j, coef i j • C j + p ^ T • E i`, where `p ^ wt j` divides `coef i j`, and suppose every
injective choice `f : Fin s → ι` has total weight `∑ i, wt (f i) ≥ e`, with `e ≤ T`. Then `p ^ e`
divides the determinant. -/
private theorem det_dvd_of_rows {s : ℕ} {ι : Type*} [Fintype ι] (p : ℤ) (wt : ι → ℕ)
    (C : ι → Fin s → ℤ) (coef : Fin s → ι → ℤ) (E : Fin s → Fin s → ℤ) {T e : ℕ} (he : e ≤ T)
    (hcoef : ∀ i j, p ^ wt j ∣ coef i j)
    (hinj : ∀ f : Fin s → ι, Function.Injective f → e ≤ ∑ i, wt (f i))
    (M : Matrix (Fin s) (Fin s) ℤ) (hM : ∀ i, M i = ∑ j, coef i j • C j + p ^ T • E i) :
    p ^ e ∣ M.det := by
  classical
  set g : Fin s → Option ι → (Fin s → ℤ) := fun i o =>
    match o with
    | some j => coef i j • C j
    | none => p ^ T • E i
  have hrow : ∀ i, M i = ∑ o : Option ι, g i o := by
    intro i
    rw [hM i, Fintype.sum_option]
    simp only [g]
    rw [add_comm]
  have hdet : M.det = Matrix.detRowAlternating (fun i => ∑ o : Option ι, g i o) := by
    rw [show M = fun i => ∑ o : Option ι, g i o from funext hrow]
    rfl
  have hexp := (Matrix.detRowAlternating (R := ℤ) (n := Fin s)).toMultilinearMap.map_sum g
  simp only [AlternatingMap.coe_multilinearMap] at hexp
  rw [hdet, hexp]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases hnone : ∃ i, r i = none
  · obtain ⟨i, hi⟩ := hnone
    have hv : (fun k => g k (r k)) = Function.update (fun k => g k (r k)) i (p ^ T • E i) := by
      ext1 k
      by_cases hk : k = i
      · subst hk
        simp [hi, g]
      · simp [Function.update_of_ne hk]
    rw [hv, AlternatingMap.map_update_smul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow p he) _
  · push Not at hnone
    have hsome : ∀ i, (r i).isSome := fun i => Option.ne_none_iff_isSome.mp (hnone i)
    set f : Fin s → ι := fun i => (r i).get (hsome i)
    have hrf : ∀ i, r i = some (f i) := fun i => (Option.some_get (hsome i)).symm
    have hv : (fun k => g k (r k)) = fun k => coef k (f k) • C (f k) := by
      ext1 k
      rw [hrf k]
    rw [hv, AlternatingMap.map_smul_univ]
    by_cases hf : Function.Injective f
    · refine dvd_mul_of_dvd_left ?_ _
      have hprod : p ^ (∑ i, wt (f i)) ∣ ∏ i, coef i (f i) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hcoef i (f i)
      exact (pow_dvd_pow p (hinj f hf)).trans hprod
    · have hz : Matrix.detRowAlternating (R := ℤ) (n := Fin s) (fun k => C (f k)) = 0 := by
        apply AlternatingMap.map_eq_zero_of_not_injective
        intro hinjC
        exact hf fun a b hab => hinjC (by simp only [hab])
      rw [hz, smul_zero]
      exact dvd_zero _

/-! ### Hensel lifting of the dependent coordinate -/

-- Evaluating at multiples of `p` gives the constant term modulo `p`.
private theorem dvd_ev2_mul_sub (Φ : Polynomial (Polynomial ℤ)) (p a b : ℤ) :
    p ∣ ev2 (p * a) (p * b) Φ - ev2 0 0 Φ := by
  simp only [ev2_apply]
  have h1 : p * b ∣ (Φ.map (Polynomial.evalRingHom (p * a))).eval (p * b) -
      (Φ.map (Polynomial.evalRingHom (p * a))).eval 0 := by
    simpa using Polynomial.sub_dvd_eval_sub (p * b) 0 (Φ.map (Polynomial.evalRingHom (p * a)))
  have h2 : p * a ∣ (Φ.coeff 0).eval (p * a) - (Φ.coeff 0).eval 0 := by
    simpa using Polynomial.sub_dvd_eval_sub (p * a) 0 (Φ.coeff 0)
  have e1 : (Φ.map (Polynomial.evalRingHom (p * a))).eval 0 = (Φ.coeff 0).eval (p * a) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  have e2 : (Φ.map (Polynomial.evalRingHom 0)).eval 0 = (Φ.coeff 0).eval 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  rw [e2]
  have := dvd_add (dvd_trans (dvd_mul_right p b) h1) (dvd_trans (dvd_mul_right p a) h2)
  rw [e1] at this
  convert this using 1
  ring

/- The Newton iteration `Φ ↦ Φ - λ (Φ ^ d - Q)` for a `d`-th root of `Q`, started at the
constant `w₁`. -/
private noncomputable def newton (Q : Polynomial (Polynomial ℤ)) (w₁ lam : ℤ) (d : ℕ) :
    ℕ → Polynomial (Polynomial ℤ)
  | 0 => Polynomial.C (Polynomial.C w₁)
  | t + 1 => newton Q w₁ lam d t -
      Polynomial.C (Polynomial.C lam) * (newton Q w₁ lam d t ^ d - Q)

private theorem ev2_newton_zero {Q : Polynomial (Polynomial ℤ)} {w₁ lam : ℤ} {d : ℕ}
    (hQ : ev2 0 0 Q = w₁ ^ d) (t : ℕ) : ev2 0 0 (newton Q w₁ lam d t) = w₁ := by
  induction t with
  | zero => simp [newton]
  | succ t ih => simp [newton, map_sub, map_mul, map_pow, ih, hQ]

/- **Newton iteration.** If `ev2 0 0 Q = w₁ ^ d` and `p ∣ d λ w₁ ^ (d - 1) - 1`, then the
`t`-th Newton iterate `Φ` satisfies `p ^ (t + 1) ∣ Φ ^ d - Q` at every point `(p a, p b)`. -/
private theorem newton_spec {Q : Polynomial (Polynomial ℤ)} {w₁ lam p : ℤ} {d : ℕ}
    (hQ : ev2 0 0 Q = w₁ ^ d) (hlam : p ∣ d * lam * w₁ ^ (d - 1) - 1) (t : ℕ) (a b : ℤ) :
    p ^ (t + 1) ∣ ev2 (p * a) (p * b) (newton Q w₁ lam d t ^ d - Q) := by
  induction t with
  | zero =>
    have h := dvd_ev2_mul_sub Q p a b
    simp only [newton, map_sub, map_pow, zero_add, pow_one]
    rw [show ev2 (p * a) (p * b) (Polynomial.C (Polynomial.C w₁)) = w₁ by simp]
    rw [hQ] at h
    have := dvd_neg.mpr h
    convert this using 1
    ring
  | succ t ih =>
    set φ := ev2 (p * a) (p * b) (newton Q w₁ lam d t)
    set q := ev2 (p * a) (p * b) Q
    set e := φ ^ d - q
    have he : p ^ (t + 1) ∣ e := by simpa [e, φ, q, map_sub, map_pow] using ih
    have hφ : p ∣ φ - w₁ := by
      have := dvd_ev2_mul_sub (newton Q w₁ lam d t) p a b
      rwa [ev2_newton_zero hQ] at this
    have hval : ev2 (p * a) (p * b) (newton Q w₁ lam d (t + 1) ^ d - Q) =
        (φ - lam * e) ^ d - q := by
      simp [newton, map_sub, map_mul, map_pow, φ, q, e]
    rw [hval]
    obtain ⟨K, hK⟩ := Polynomial.binomExpansion ((Polynomial.X : Polynomial ℤ) ^ d) φ (-(lam * e))
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
      Polynomial.eval_mul] at hK
    have hexp : (φ - lam * e) ^ d - q =
        e * (1 - d * lam * φ ^ (d - 1)) + K * (lam * e) ^ 2 := by
      have h' : (φ - lam * e) ^ d = (φ + -(lam * e)) ^ d := by ring
      rw [h', hK]
      simp only [Polynomial.eval_C, e]
      ring
    rw [hexp]
    -- `p ∣ 1 - d λ φ ^ (d - 1)`
    have hpow : p ∣ φ ^ (d - 1) - w₁ ^ (d - 1) :=
      hφ.trans (sub_dvd_pow_sub_pow φ w₁ (d - 1))
    have hunit : p ∣ 1 - d * lam * φ ^ (d - 1) := by
      have : 1 - d * lam * φ ^ (d - 1) =
          -(d * lam * w₁ ^ (d - 1) - 1) - d * lam * (φ ^ (d - 1) - w₁ ^ (d - 1)) := by ring
      rw [this]
      exact dvd_sub (dvd_neg.mpr hlam) (dvd_mul_of_dvd_right hpow _)
    refine dvd_add ?_ ?_
    · rw [pow_succ]
      exact mul_dvd_mul he hunit
    · have h2 : p ^ (t + 1 + 1) ∣ e ^ 2 := by
        have : p ^ (t + 1 + 1) ∣ p ^ ((t + 1) * 2) := pow_dvd_pow p (by omega)
        exact this.trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd he 2)
      exact dvd_mul_of_dvd_right (by rw [mul_pow]; exact dvd_mul_of_dvd_right h2 _) _

/- **Hensel uniqueness for `d`-th powers.** If `φ ≡ w ≡ w₁ (mod p)`, `p ^ T ∣ φ ^ d - w ^ d` and
`p ∤ d w₁ ^ (d - 1)`, then `p ^ T ∣ φ - w`. -/
private theorem pow_dvd_sub_of_pow_dvd {p : ℕ} (hp : p.Prime) {d T : ℕ} {φ w w₁ : ℤ}
    (hφ : (p : ℤ) ∣ φ - w₁) (hw : (p : ℤ) ∣ w - w₁) (hunit : ¬ (p : ℤ) ∣ d * w₁ ^ (d - 1))
    (h : (p : ℤ) ^ T ∣ φ ^ d - w ^ d) : (p : ℤ) ^ T ∣ φ - w := by
  have hgeom := geom_sum₂_mul φ w d
  set S := ∑ i ∈ Finset.range d, φ ^ i * w ^ (d - 1 - i)
  have hS : ¬ (p : ℤ) ∣ S := by
    intro hdvd
    apply hunit
    have hz : ((S : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mpr hdvd
    have hφz : ((φ : ℤ) : ZMod p) = (w₁ : ZMod p) := by
      rw [← sub_eq_zero, ← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hφ
    have hwz : ((w : ℤ) : ZMod p) = (w₁ : ZMod p) := by
      rw [← sub_eq_zero, ← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hw
    have hSz : ((S : ℤ) : ZMod p) = (d : ZMod p) * (w₁ : ZMod p) ^ (d - 1) := by
      simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_pow, hφz, hwz]
      rw [Finset.sum_congr rfl fun i hi => by
        rw [← pow_add, Nat.add_sub_cancel' (by simp at hi; omega)]]
      simp
    rw [hSz] at hz
    have : ((d * w₁ ^ (d - 1) : ℤ) : ZMod p) = 0 := by push_cast; exact hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  have hcop : IsCoprime ((p : ℤ) ^ T) S :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr hS)
  rw [← hgeom] at h
  exact hcop.dvd_of_dvd_mul_left h

/-! ### The local determinant estimate on the surface -/

@[simp] private theorem ev2_CC (x z r : ℤ) : ev2 x z (Polynomial.C (Polynomial.C r)) = r := by
  simp

@[simp] private theorem ev2_CX (x z : ℤ) : ev2 x z (Polynomial.C Polynomial.X) = x := by
  simp [ev2_apply]

@[simp] private theorem ev2_X (x z : ℤ) : ev2 x z Polynomial.X = z := by
  simp [ev2_apply]

-- Expansion of a bivariate evaluation as a double sum over a square of exponents.
private theorem ev2_eq_sum (Ψ : Polynomial (Polynomial ℤ)) {N : ℕ} (hN : Ψ.natDegree ≤ N)
    (hN' : ∀ j, (Ψ.coeff j).natDegree ≤ N) (x z : ℤ) :
    ev2 x z Ψ = ∑ μ : Fin (N + 1) × Fin (N + 1),
      (Ψ.coeff μ.2).coeff μ.1 * x ^ (μ.1 : ℕ) * z ^ (μ.2 : ℕ) := by
  rw [ev2_apply]
  have hdeg : (Ψ.map (Polynomial.evalRingHom x)).natDegree < N + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
  rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom,
    Polynomial.eval_eq_sum_range' (n := N + 1) (by have := hN' j; omega), Finset.sum_range,
    Finset.sum_mul]

/- **The local determinant divisibility.** Let `s` points `(u, v, w)` satisfy
`w ^ d = u ^ d + ε v ^ d + c'` and be congruent modulo the prime `p` to a base point
`(u₁, v₁, w₁)` of the same equation with `p ∤ d w₁ ^ (d - 1)`. Then for every family of `s`
monomials `u ^ eu m v ^ ev m w ^ ew m`, the determinant of their values at the points is divisible
by `p ^ e`, for every `e` with `6 e ≤ 6 τ s - τ (τ + 1) (τ + 2)`. -/
private theorem det_monomials_dvd {s d p : ℕ} (hp : p.Prime) {ε c' u₁ v₁ w₁ : ℤ}
    (eu ev ew : Fin s → ℕ) (P : Fin s → ℤ × ℤ × ℤ)
    (hbase : w₁ ^ d = u₁ ^ d + ε * v₁ ^ d + c')
    (hunit : ¬ (p : ℤ) ∣ d * w₁ ^ (d - 1))
    (hP : ∀ i, (P i).2.2 ^ d = (P i).1 ^ d + ε * (P i).2.1 ^ d + c')
    (hu : ∀ i, (p : ℤ) ∣ (P i).1 - u₁) (hv : ∀ i, (p : ℤ) ∣ (P i).2.1 - v₁)
    (hw : ∀ i, (p : ℤ) ∣ (P i).2.2 - w₁)
    {τ e : ℕ} (he : 6 * (e : ℤ) ≤ 6 * τ * s - (τ * (τ + 1) * (τ + 2) : ℕ)) :
    (p : ℤ) ^ e ∣ (Matrix.of fun i m =>
      (P i).1 ^ eu m * (P i).2.1 ^ ev m * (P i).2.2 ^ ew m).det := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  -- an inverse of `d w₁ ^ (d - 1)` modulo `p`
  obtain ⟨lam, hlam⟩ : ∃ lam : ℤ, (p : ℤ) ∣ d * lam * w₁ ^ (d - 1) - 1 := by
    have hcop : IsCoprime (p : ℤ) (d * w₁ ^ (d - 1)) :=
      (Prime.coprime_iff_not_dvd hpZ).mpr hunit
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b, ⟨-a, by linear_combination hab⟩⟩
  set T := max e 1 with hT
  set Qt : Polynomial (Polynomial ℤ) :=
    (Polynomial.C (Polynomial.C u₁) + Polynomial.C Polynomial.X) ^ d +
      Polynomial.C (Polynomial.C ε) * (Polynomial.C (Polynomial.C v₁) + Polynomial.X) ^ d +
      Polynomial.C (Polynomial.C c') with hQt
  have hQev : ∀ x z, ev2 x z Qt = (u₁ + x) ^ d + ε * (v₁ + z) ^ d + c' := by
    intro x z
    simp only [Qt, map_add, map_mul, map_pow, ev2_CC, ev2_CX, ev2_X]
  have hQ0 : ev2 0 0 Qt = w₁ ^ d := by rw [hQev, hbase]; ring
  set Φ := newton Qt w₁ lam d (T - 1)
  have hΦ : ∀ a b : ℤ, (p : ℤ) ^ T ∣ ev2 (p * a) (p * b) (Φ ^ d - Qt) := by
    intro a b
    have := newton_spec (p := (p : ℤ)) hQ0 hlam (T - 1) a b
    rwa [Nat.sub_add_cancel (le_max_right e 1)] at this
  choose a ha using hu
  choose b hb using hv
  have hua : ∀ i, u₁ + p * a i = (P i).1 := fun i => by linarith [ha i]
  have hvb : ∀ i, v₁ + p * b i = (P i).2.1 := fun i => by linarith [hb i]
  -- each `w`-coordinate agrees with `Φ` modulo `p ^ T`
  have hwΦ : ∀ i, (p : ℤ) ^ T ∣ ev2 (p * a i) (p * b i) Φ - (P i).2.2 := by
    intro i
    have h1 := hΦ (a i) (b i)
    rw [map_sub, map_pow, hQev, hua, hvb, ← hP i] at h1
    refine pow_dvd_sub_of_pow_dvd hp ?_ (hw i) hunit h1
    have := dvd_ev2_mul_sub Φ p (a i) (b i)
    rwa [ev2_newton_zero hQ0] at this
  -- the polynomials giving the monomials
  set Ψ : Fin s → Polynomial (Polynomial ℤ) := fun m =>
    (Polynomial.C (Polynomial.C u₁) + Polynomial.C Polynomial.X) ^ eu m *
      (Polynomial.C (Polynomial.C v₁) + Polynomial.X) ^ ev m * Φ ^ ew m with hΨ
  have hΨev : ∀ i m, ev2 (p * a i) (p * b i) (Ψ m) =
      (P i).1 ^ eu m * (P i).2.1 ^ ev m * (ev2 (p * a i) (p * b i) Φ) ^ ew m := by
    intro i m
    simp only [Ψ, map_mul, map_pow, map_add, ev2_CC, ev2_CX, ev2_X, hua, hvb]
  -- a common degree bound
  obtain ⟨N, hN, hN'⟩ : ∃ N, (∀ m, (Ψ m).natDegree ≤ N) ∧
      ∀ m j, ((Ψ m).coeff j).natDegree ≤ N := by
    set F : Fin s → ℕ := fun m => (Ψ m).natDegree +
      ∑ j ∈ Finset.range ((Ψ m).natDegree + 1), ((Ψ m).coeff j).natDegree
    have hF : ∀ m, F m ≤ ∑ m, F m := fun m =>
      Finset.single_le_sum (f := F) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
    refine ⟨∑ m, F m, fun m => le_trans (Nat.le_add_right _ _) (hF m), fun m j => ?_⟩
    by_cases hj : j ≤ (Ψ m).natDegree
    · calc ((Ψ m).coeff j).natDegree
          ≤ ∑ j ∈ Finset.range ((Ψ m).natDegree + 1), ((Ψ m).coeff j).natDegree :=
            Finset.single_le_sum (f := fun j => ((Ψ m).coeff j).natDegree)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ ≤ F m := Nat.le_add_left _ _
        _ ≤ _ := hF m
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.natDegree_zero]
      exact Nat.zero_le _
  -- error terms
  have herr : ∀ i m, (p : ℤ) ^ T ∣ (P i).1 ^ eu m * (P i).2.1 ^ ev m * (P i).2.2 ^ ew m -
      ev2 (p * a i) (p * b i) (Ψ m) := by
    intro i m
    rw [hΨev]
    have : (P i).1 ^ eu m * (P i).2.1 ^ ev m * (P i).2.2 ^ ew m -
        (P i).1 ^ eu m * (P i).2.1 ^ ev m * (ev2 (p * a i) (p * b i) Φ) ^ ew m =
        -((P i).1 ^ eu m * (P i).2.1 ^ ev m) *
          ((ev2 (p * a i) (p * b i) Φ) ^ ew m - (P i).2.2 ^ ew m) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right ((hwΦ i).trans (sub_dvd_pow_sub_pow _ _ _)) _
  choose E hE using herr
  refine det_dvd_of_rows (p : ℤ) (fun μ : Fin (N + 1) × Fin (N + 1) => (μ.1 : ℕ) + μ.2)
    (fun μ m => ((Ψ m).coeff μ.2).coeff μ.1)
    (fun i μ => (p * a i) ^ (μ.1 : ℕ) * (p * b i) ^ (μ.2 : ℕ)) E (T := T)
    (le_max_left e 1) ?_ ?_ _ ?_
  · intro i μ
    simp only [mul_pow, pow_add]
    exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_right _ _)
  · intro f hf
    have hge := sum_weight_ge (fun i => (((f i).1 : ℕ), ((f i).2 : ℕ))) (by
      intro i j hij
      simp only [Prod.mk.injEq] at hij
      exact hf (Prod.ext (Fin.ext hij.1) (Fin.ext hij.2))) τ
    have : (e : ℤ) ≤ ∑ i, ((((f i).1 : ℕ) + ((f i).2 : ℕ) : ℕ) : ℤ) := by linarith
    exact_mod_cast this
  · intro i
    ext m
    simp only [Matrix.of_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hE i m
    rw [ev2_eq_sum (Ψ m) (hN m) (hN' m)] at h1
    have hsum : ∑ μ : Fin (N + 1) × Fin (N + 1),
        (p * a i) ^ (μ.1 : ℕ) * (p * b i) ^ (μ.2 : ℕ) * ((Ψ m).coeff μ.2).coeff μ.1 =
        ∑ μ : Fin (N + 1) × Fin (N + 1),
          ((Ψ m).coeff μ.2).coeff μ.1 * (p * a i) ^ (μ.1 : ℕ) * (p * b i) ^ (μ.2 : ℕ) :=
      Finset.sum_congr rfl fun μ _ => by ring
    rw [hsum]
    linarith [h1]

/- **Hadamard-type size bound.** If the entries of the column `m` of an integer matrix are at
most `Bd m > 0` in absolute value, its determinant is at most `s! ∏ Bd m` in absolute value. -/
private theorem abs_det_le_prod {s : ℕ} (M : Matrix (Fin s) (Fin s) ℤ) (Bd : Fin s → ℝ)
    (hB : ∀ m, 0 < Bd m) (hM : ∀ i m, |(M i m : ℝ)| ≤ Bd m) :
    |(M.det : ℝ)| ≤ (s.factorial : ℝ) * ∏ m, Bd m := by
  classical
  set M' : Matrix (Fin s) (Fin s) ℝ :=
    (M.map (Int.cast : ℤ → ℝ)) * Matrix.diagonal fun m => (Bd m)⁻¹
  have hM' : ∀ i m, AbsoluteValue.abs (M' i m) ≤ 1 := by
    intro i m
    simp only [M', Matrix.mul_diagonal, Matrix.map_apply, AbsoluteValue.abs_apply]
    rw [abs_mul, abs_inv, abs_of_pos (hB m)]
    exact (div_le_one (hB m)).mpr (hM i m) |>.trans_eq' (by ring)
  have hle := Matrix.det_le hM'
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, one_pow, nsmul_eq_mul, mul_one] at hle
  have hdet : M'.det = (M.det : ℝ) * ∏ m, (Bd m)⁻¹ := by
    simp only [M', Matrix.det_mul, Matrix.det_diagonal]
    congr 1
    exact (RingHom.map_det (Int.castRingHom ℝ) M).symm
  rw [hdet, abs_mul, Finset.abs_prod] at hle
  have hprod : ∏ m, |(Bd m)⁻¹| = (∏ m, Bd m)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun m _ => by rw [abs_inv, abs_of_pos (hB m)]
  rw [hprod] at hle
  have hpos : 0 < ∏ m, Bd m := Finset.prod_pos fun m _ => hB m
  rwa [← div_eq_mul_inv, div_le_iff₀ hpos] at hle

/-! ### The auxiliary polynomial of a residue class -/

/- The value of the monomial `x ^ i y ^ j z ^ l` at a point `(x, y, z)`. -/
private def monoVal (m : ℕ × ℕ × ℕ) (P : ℤ × ℤ × ℤ) : ℤ := P.1 ^ m.1 * P.2.1 ^ m.2.1 * P.2.2 ^ m.2.2

private theorem abs_monoVal_le {B : ℕ} (m : ℕ × ℕ × ℕ) {P : ℤ × ℤ × ℤ}
    (hP : |P.1| ≤ B ∧ |P.2.1| ≤ B ∧ |P.2.2| ≤ B) :
    |monoVal m P| ≤ (B : ℤ) ^ (m.1 + m.2.1 + m.2.2) := by
  rw [monoVal, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, pow_add, pow_add]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hP.1 m.1
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hP.2.1 m.2.1
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hP.2.2 m.2.2
  have h0 : (0 : ℤ) ≤ (B : ℤ) ^ m.1 := by positivity
  have h0' : (0 : ℤ) ≤ (B : ℤ) ^ m.2.1 := by positivity
  calc |P.1| ^ m.1 * |P.2.1| ^ m.2.1 * |P.2.2| ^ m.2.2
      ≤ (B : ℤ) ^ m.1 * (B : ℤ) ^ m.2.1 * |P.2.2| ^ m.2.2 := by
        gcongr
    _ ≤ _ := by gcongr

/- **The determinant vanishes on a residue class.** For `s` points of
`y ^ d = x ^ d + z ^ d - c` in the box `[-B, B] ^ 3`, all congruent modulo a prime `p` with
`p ∤ d` and `p ∤ c` to a point of the surface, the determinant of `s` monomials at the points
vanishes as soon as `p ^ e > s! B ^ D`, where `D` is the total degree of the monomials and
`6 e ≤ 6 τ s - τ (τ + 1) (τ + 2)`. -/
private theorem det_class_eq_zero {d p s B : ℕ} (hp : p.Prime) (hpd : ¬ (p : ℤ) ∣ d) {c : ℤ}
    (hpc : ¬ (p : ℤ) ∣ c) (hB : 1 ≤ B) (mono : Fin s → ℕ × ℕ × ℕ) (P₀ : ℤ × ℤ × ℤ)
    (P : Fin s → ℤ × ℤ × ℤ)
    (hS₀ : P₀.2.1 ^ d = P₀.1 ^ d + P₀.2.2 ^ d - c)
    (hS : ∀ i, (P i).2.1 ^ d = (P i).1 ^ d + (P i).2.2 ^ d - c)
    (hx : ∀ i, (p : ℤ) ∣ (P i).1 - P₀.1) (hy : ∀ i, (p : ℤ) ∣ (P i).2.1 - P₀.2.1)
    (hz : ∀ i, (p : ℤ) ∣ (P i).2.2 - P₀.2.2)
    (hbox : ∀ i, |(P i).1| ≤ B ∧ |(P i).2.1| ≤ B ∧ |(P i).2.2| ≤ B)
    {τ e : ℕ} (he : 6 * (e : ℤ) ≤ 6 * τ * s - (τ * (τ + 1) * (τ + 2) : ℕ))
    (hbig : (s.factorial : ℝ) * (B : ℝ) ^ (∑ m, ((mono m).1 + (mono m).2.1 + (mono m).2.2)) <
      (p : ℝ) ^ e) :
    (Matrix.of fun i m => monoVal (mono m) (P i)).det = 0 := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hpd (by simp)
  have hunit : ∀ w : ℤ, ¬ (p : ℤ) ∣ w → ¬ (p : ℤ) ∣ d * w ^ (d - 1) := by
    intro w hw h
    rcases hpZ.dvd_or_dvd h with h1 | h1
    · exact hpd h1
    · exact hw (hpZ.dvd_of_dvd_pow h1)
  have hdvd : (p : ℤ) ^ e ∣ (Matrix.of fun i m => monoVal (mono m) (P i)).det := by
    by_cases hy₀ : (p : ℤ) ∣ P₀.2.1
    · by_cases hx₀ : (p : ℤ) ∣ P₀.1
      · have hz₀ : ¬ (p : ℤ) ∣ P₀.2.2 := by
          intro hz₀
          apply hpc
          have hc : c = P₀.1 ^ d + P₀.2.2 ^ d - P₀.2.1 ^ d := by linarith [hS₀]
          rw [hc]
          exact dvd_sub (dvd_add (dvd_pow hx₀ hd0) (dvd_pow hz₀ hd0)) (dvd_pow hy₀ hd0)
        have h := det_monomials_dvd hp (ε := -1) (c' := c) (u₁ := P₀.2.1) (v₁ := P₀.1)
          (w₁ := P₀.2.2) (fun m => (mono m).2.1) (fun m => (mono m).1) (fun m => (mono m).2.2)
          (fun i => ((P i).2.1, (P i).1, (P i).2.2)) (by linarith [hS₀]) (hunit _ hz₀)
          (fun i => by dsimp only; linarith [hS i]) hy hx hz he
        convert h using 2
        ext i m
        simp only [Matrix.of_apply, monoVal]
        ring
      · have h := det_monomials_dvd hp (ε := -1) (c' := c) (u₁ := P₀.2.1) (v₁ := P₀.2.2)
          (w₁ := P₀.1) (fun m => (mono m).2.1) (fun m => (mono m).2.2) (fun m => (mono m).1)
          (fun i => ((P i).2.1, (P i).2.2, (P i).1)) (by linarith [hS₀]) (hunit _ hx₀)
          (fun i => by dsimp only; linarith [hS i]) hy hz hx he
        convert h using 2
        ext i m
        simp only [Matrix.of_apply, monoVal]
        ring
    · have h := det_monomials_dvd hp (ε := 1) (c' := -c) (u₁ := P₀.1) (v₁ := P₀.2.2)
        (w₁ := P₀.2.1) (fun m => (mono m).1) (fun m => (mono m).2.2) (fun m => (mono m).2.1)
        (fun i => ((P i).1, (P i).2.2, (P i).2.1)) (by linarith [hS₀]) (hunit _ hy₀)
        (fun i => by dsimp only; linarith [hS i]) hx hz hy he
      convert h using 2
      ext i m
      simp only [Matrix.of_apply, monoVal]
      ring
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have h1 := abs_det_le_prod (Matrix.of fun i m => monoVal (mono m) (P i))
    (fun m => (B : ℝ) ^ ((mono m).1 + (mono m).2.1 + (mono m).2.2))
    (fun m => pow_pos hBpos _) (fun i m => by
      have := abs_monoVal_le (mono m) (hbox i)
      simp only [Matrix.of_apply]
      exact_mod_cast this)
  rw [Finset.prod_pow_eq_pow_sum] at h1
  have hlt : |(Matrix.of fun i m => monoVal (mono m) (P i)).det| < (p : ℤ) ^ e := by
    have : (|(Matrix.of fun i m => monoVal (mono m) (P i)).det| : ℝ) < (p : ℝ) ^ e := by
      linarith
    exact_mod_cast this
  exact Int.eq_zero_of_abs_lt_dvd hdvd hlt

section Siegel

attribute [local instance] Matrix.seminormedAddCommGroup

/- **The auxiliary coefficients.** If the determinant of `s` monomials of degree at most `k`
vanishes at every `s` distinct points of a finite set `𝒞` in the box `[-B, B] ^ 3`, there are
integer coefficients `g ≠ 0`, of absolute value at most `(s B ^ k) ^ s`, with
`∑ m, g m * monoVal (mono m) P = 0` for every `P ∈ 𝒞`. -/
private theorem exists_aux_coeffs {s k B : ℕ} (hs : 0 < s) (hB : 1 ≤ B) (mono : Fin s → ℕ × ℕ × ℕ)
    (hdeg : ∀ m, (mono m).1 + (mono m).2.1 + (mono m).2.2 ≤ k) (𝒞 : Finset (ℤ × ℤ × ℤ))
    (hbox : ∀ P ∈ 𝒞, |P.1| ≤ B ∧ |P.2.1| ≤ B ∧ |P.2.2| ≤ B)
    (hdet : ∀ P : Fin s → ℤ × ℤ × ℤ, Function.Injective P → (∀ i, P i ∈ 𝒞) →
      (Matrix.of fun i m => monoVal (mono m) (P i)).det = 0) :
    ∃ g : Fin s → ℤ, g ≠ 0 ∧ (∀ m, ((|g m| : ℤ) : ℝ) ≤ ((s : ℝ) * (B : ℝ) ^ k) ^ s) ∧
      ∀ P ∈ 𝒞, ∑ m, g m * monoVal (mono m) P = 0 := by
  classical
  set v : ℤ × ℤ × ℤ → (Fin s → ℚ) := fun P m => (monoVal (mono m) P : ℚ) with hv
  obtain ⟨b, hbt, hspan, hli⟩ := exists_linearIndependent ℚ (v '' (𝒞 : Set (ℤ × ℤ × ℤ)))
  have hbfin : b.Finite := (𝒞.finite_toSet.image v).subset hbt
  have hpre : ∀ x : b, ∃ P ∈ 𝒞, v P = x := fun x => by
    obtain ⟨P, hP, hPx⟩ := hbt x.2
    exact ⟨P, hP, hPx⟩
  choose pt hpt hptv using hpre
  have hpt_inj : Function.Injective pt := by
    intro x y hxy
    apply Subtype.ext
    rw [← hptv x, ← hptv y, hxy]
  have : Fintype b := hbfin.fintype
  have hcard_le : Fintype.card b ≤ s := by
    have := hli.fintype_card_le_finrank
    simpa using this
  have hcard_lt : Fintype.card b < s := by
    refine lt_of_le_of_ne hcard_le fun heq => ?_
    let eqv : Fin s ≃ b := (Fintype.equivFinOfCardEq heq).symm
    set P : Fin s → ℤ × ℤ × ℤ := fun i => pt (eqv i)
    have hPinj : Function.Injective P := hpt_inj.comp eqv.injective
    have h0 := hdet P hPinj (fun i => hpt _)
    set A : Matrix (Fin s) (Fin s) ℚ :=
      (Matrix.of fun i m => monoVal (mono m) (P i)).map (Int.cast : ℤ → ℚ)
    have hA : A.det = 0 := by
      have := RingHom.map_det (Int.castRingHom ℚ) (Matrix.of fun i m => monoVal (mono m) (P i))
      rw [h0, map_zero] at this
      exact this.symm
    obtain ⟨w, hw, hwA⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hA
    have hli' : LinearIndependent ℚ (fun i => ((eqv i : b) : Fin s → ℚ)) :=
      hli.comp eqv eqv.injective
    rw [Fintype.linearIndependent_iff] at hli'
    apply hw
    funext i
    refine hli' w ?_ i
    funext m
    have := congrFun hwA m
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hptv (eqv i)]
    simp [A, v, P]
  by_cases hr : Fintype.card b = 0
  · refine ⟨Pi.single ⟨0, hs⟩ 1, ?_, ?_, ?_⟩
    · intro h
      have := congrFun h ⟨0, hs⟩
      simp at this
    · intro m
      have h1 : (1 : ℝ) ≤ (s : ℝ) * (B : ℝ) ^ k := by
        have : (1 : ℝ) ≤ s := by exact_mod_cast hs
        have : (1 : ℝ) ≤ (B : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hB)
        nlinarith
      have h2 : (1 : ℝ) ≤ ((s : ℝ) * (B : ℝ) ^ k) ^ s := one_le_pow₀ h1
      by_cases hm : m = ⟨0, hs⟩
      · subst hm
        simp only [Pi.single_eq_same, abs_one, Int.cast_one]
        exact h2
      · simp only [Pi.single_eq_of_ne hm, abs_zero, Int.cast_zero]
        linarith
    · intro P hP
      have hbE : b = ∅ := by
        have := Fintype.card_eq_zero_iff.mp hr
        exact Set.isEmpty_coe_sort.mp this
      have hvP : v P = 0 := by
        have hmem : v P ∈ Submodule.span ℚ (v '' (𝒞 : Set (ℤ × ℤ × ℤ))) :=
          Submodule.subset_span ⟨P, hP, rfl⟩
        rw [← hspan, hbE, Submodule.span_empty, Submodule.mem_bot] at hmem
        exact hmem
      have h0 : monoVal (mono ⟨0, hs⟩) P = 0 := by
        have := congrFun hvP ⟨0, hs⟩
        simpa [v] using this
      rw [Finset.sum_eq_single ⟨0, hs⟩ (fun m _ hm => by simp [Pi.single_eq_of_ne hm])
        (by simp)]
      simp [h0]
  · set r := Fintype.card b
    let eqv : Fin r ≃ b := (Fintype.equivFin b).symm
    set A : Matrix (Fin r) (Fin s) ℤ := Matrix.of fun i m => monoVal (mono m) (pt (eqv i))
    obtain ⟨t, ht0, hAt, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A
      (by simpa using hcard_lt) (by simpa using Nat.pos_of_ne_zero hr)
    refine ⟨t, ht0, ?_, ?_⟩
    · intro m
      have hBk : (1 : ℝ) ≤ (B : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hB)
      have hAn : ‖A‖ ≤ (B : ℝ) ^ k := by
        rw [Matrix.norm_le_iff (by positivity)]
        intro i j
        rw [Int.norm_eq_abs]
        have h := abs_monoVal_le (mono j) (hbox _ (hpt (eqv i)))
        have h' : ((|monoVal (mono j) (pt (eqv i))| : ℤ) : ℝ) ≤ (B : ℝ) ^ ((mono j).1 +
            (mono j).2.1 + (mono j).2.2) := by exact_mod_cast h
        calc _ = ((|monoVal (mono j) (pt (eqv i))| : ℤ) : ℝ) := by
              simp [A, Int.cast_abs]
          _ ≤ _ := h'
          _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hB) (hdeg j)
      have hmax : max 1 ‖A‖ ≤ (B : ℝ) ^ k := max_le hBk hAn
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have hbase : (Fintype.card (Fin s) : ℝ) * max 1 ‖A‖ ≤ (s : ℝ) * (B : ℝ) ^ k := by
        rw [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left hmax (by positivity)
      have hbase1 : (1 : ℝ) ≤ (Fintype.card (Fin s) : ℝ) * max 1 ‖A‖ := by
        rw [Fintype.card_fin]
        nlinarith [le_max_left (1 : ℝ) ‖A‖]
      have hexp : ((Fintype.card (Fin r) : ℝ) / ((Fintype.card (Fin s) : ℝ) -
          (Fintype.card (Fin r) : ℝ))) ≤ (s : ℝ) := by
        rw [Fintype.card_fin, Fintype.card_fin]
        have hlt : (r : ℝ) + 1 ≤ s := by exact_mod_cast hcard_lt
        rw [div_le_iff₀ (by linarith)]
        have hr0 : (0 : ℝ) ≤ r := by positivity
        nlinarith
      have htm : ((|t m| : ℤ) : ℝ) ≤ ‖t‖ := by
        rw [Int.cast_abs, ← Int.norm_eq_abs]
        exact norm_le_pi_norm t m
      calc ((|t m| : ℤ) : ℝ) ≤ ‖t‖ := htm
        _ ≤ _ := htn
        _ ≤ ((s : ℝ) * (B : ℝ) ^ k) ^ ((Fintype.card (Fin r) : ℝ) /
              ((Fintype.card (Fin s) : ℝ) - (Fintype.card (Fin r) : ℝ))) :=
            Real.rpow_le_rpow (by positivity) hbase (by
              rw [Fintype.card_fin, Fintype.card_fin]
              have hlt : (r : ℝ) + 1 ≤ s := by exact_mod_cast hcard_lt
              exact div_nonneg (by positivity) (by linarith))
        _ ≤ ((s : ℝ) * (B : ℝ) ^ k) ^ (s : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (le_trans hbase1 hbase) hexp
        _ = _ := Real.rpow_natCast _ _
    · intro P hP
      set L : (Fin s → ℚ) →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun m => (t m : ℚ))
      have hL : ∀ w, L w = ∑ m, w m * (t m : ℚ) := by
        intro w
        simp [L, Fintype.linearCombination_apply, smul_eq_mul]
      have hLb : ∀ x ∈ b, L x = 0 := by
        intro x hx
        have hx' : x = v (pt (eqv (eqv.symm ⟨x, hx⟩))) := by
          rw [Equiv.apply_symm_apply, hptv]
        have hrow := congrFun hAt (eqv.symm ⟨x, hx⟩)
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A, Matrix.of_apply] at hrow
        rw [hx', hL]
        simp only [v]
        exact_mod_cast hrow
      have hspan_le : Submodule.span ℚ b ≤ LinearMap.ker L :=
        Submodule.span_le.mpr fun x hx => hLb x hx
      have hvP : v P ∈ Submodule.span ℚ b := by
        rw [hspan]
        exact Submodule.subset_span ⟨P, hP, rfl⟩
      have h0 := hspan_le hvP
      rw [LinearMap.mem_ker, hL] at h0
      have h0' : ((∑ m, t m * monoVal (mono m) P : ℤ) : ℚ) = 0 := by
        push_cast
        rw [← h0]
        exact Finset.sum_congr rfl fun m _ => by simp [v, mul_comm]
      exact_mod_cast h0'

end Siegel

/-! ### The ℓ¹ size of integer polynomials -/

/- The sum of the absolute values of the coefficients of an integer polynomial. -/
private def l1 (f : Polynomial ℤ) : ℤ := f.sum fun _ a => |a|

private theorem l1_eq_sum_of_subset {f : Polynomial ℤ} {s : Finset ℕ} (hs : f.support ⊆ s) :
    l1 f = ∑ n ∈ s, |f.coeff n| :=
  Polynomial.sum_eq_of_subset _ (fun _ => abs_zero) hs

private theorem l1_nonneg (f : Polynomial ℤ) : 0 ≤ l1 f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem abs_coeff_le_l1 (f : Polynomial ℤ) (n : ℕ) : |f.coeff n| ≤ l1 f := by
  by_cases hn : n ∈ f.support
  · exact Finset.single_le_sum (f := fun n => |f.coeff n|) (fun _ _ => abs_nonneg _) hn
  · rw [Polynomial.notMem_support_iff.mp hn, abs_zero]
    exact l1_nonneg f

private theorem l1_zero : l1 0 = 0 := by simp [l1]

private theorem l1_monomial (n : ℕ) (a : ℤ) : l1 (Polynomial.monomial n a) = |a| := by
  rw [l1, Polynomial.sum_monomial_index _ _ abs_zero]

private theorem l1_C (a : ℤ) : l1 (Polynomial.C a) = |a| := by
  rw [← Polynomial.monomial_zero_left]
  exact l1_monomial 0 a

private theorem l1_one : l1 1 = 1 := by
  rw [← Polynomial.C_1, l1_C, abs_one]

private theorem l1_X : l1 Polynomial.X = 1 := by
  rw [← Polynomial.monomial_one_one_eq_X, l1_monomial, abs_one]

private theorem l1_add_le (f g : Polynomial ℤ) : l1 (f + g) ≤ l1 f + l1 g := by
  classical
  rw [l1_eq_sum_of_subset (Polynomial.support_add (p := f) (q := g)),
    l1_eq_sum_of_subset (Finset.subset_union_left (s₁ := f.support) (s₂ := g.support)),
    l1_eq_sum_of_subset (Finset.subset_union_right (s₁ := f.support) (s₂ := g.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [Polynomial.coeff_add]; exact abs_add_le _ _

private theorem l1_neg (f : Polynomial ℤ) : l1 (-f) = l1 f := by
  rw [l1, l1, Polynomial.sum_def, Polynomial.sum_def, Polynomial.support_neg]
  exact Finset.sum_congr rfl fun n _ => by rw [Polynomial.coeff_neg, abs_neg]

private theorem l1_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    l1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := l1_add_le (f a) (∑ i ∈ s, f i)
    linarith

private theorem l1_mul_le (f g : Polynomial ℤ) : l1 (f * g) ≤ l1 f * l1 g := by
  rw [Polynomial.mul_eq_sum_sum]
  calc l1 (∑ i ∈ f.support, g.sum fun j a => Polynomial.monomial (i + j) (f.coeff i * a))
      ≤ ∑ i ∈ f.support, l1 (g.sum fun j a => Polynomial.monomial (i + j) (f.coeff i * a)) :=
        l1_sum_le _ _
    _ ≤ ∑ i ∈ f.support, |f.coeff i| * l1 g := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Polynomial.sum_def]
        refine (l1_sum_le _ _).trans ?_
        have hg : l1 g = ∑ j ∈ g.support, |g.coeff j| := rfl
        rw [hg, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by rw [l1_monomial, abs_mul]
    _ = l1 f * l1 g := by
        have hf : l1 f = ∑ i ∈ f.support, |f.coeff i| := rfl
        rw [hf, Finset.sum_mul]

private theorem l1_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    l1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (l1_nonneg _))

private theorem l1_pow_le (f : Polynomial ℤ) (n : ℕ) : l1 (f ^ n) ≤ l1 f ^ n := by
  induction n with
  | zero => simp [l1_one]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (l1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (l1_nonneg _))

private theorem l1_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial ℤ)) {b : ℤ}
    (h : ∀ i j, l1 (M i j) ≤ b) : l1 M.det ≤ n.factorial * b ^ n := by
  rw [Matrix.det_apply]
  refine (l1_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm (Fin n), l1 (Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm (Fin n), b ^ n := Finset.sum_le_sum fun σ _ => by
        have hs : l1 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) = l1 (∏ i, M (σ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
          · rw [h1, one_smul]
          · rw [h1, Units.neg_smul, one_smul, l1_neg]
        rw [hs]
        refine (l1_prod_le _ _).trans ?_
        calc ∏ i, l1 (M (σ i) i) ≤ ∏ _i : Fin n, b :=
              Finset.prod_le_prod₀ (fun i _ => l1_nonneg _) (fun i _ => h _ _)
          _ = b ^ n := by simp
    _ = n.factorial * b ^ n := by simp [Finset.card_univ, Fintype.card_perm]

private theorem abs_eval_le (f : Polynomial ℤ) (x : ℤ) {N : ℕ} (hN : f.natDegree ≤ N) :
    |f.eval x| ≤ l1 f * (max 1 |x|) ^ N := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  have hf : l1 f = ∑ n ∈ f.support, |f.coeff n| := rfl
  rw [hf, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [abs_mul, abs_pow]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |x| ^ n ≤ (max 1 |x|) ^ n := pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) n
    _ ≤ (max 1 |x|) ^ N :=
        pow_le_pow_right₀ (le_max_left _ _) ((Polynomial.le_natDegree_of_mem_supp n hn).trans hN)

-- Each entry of the Sylvester matrix is a coefficient of `f`, a coefficient of `g`, or zero.
private theorem sylvester_entry {A : Type*} [CommRing A] (f g : Polynomial A) (m n : ℕ)
    (i j : Fin (m + n)) :
    (∃ k, Polynomial.sylvester f g m n i j = f.coeff k) ∨
      (∃ k, Polynomial.sylvester f g m n i j = g.coeff k) ∨
      Polynomial.sylvester f g m n i j = 0 := by
  rw [Polynomial.sylvester, Matrix.of_apply]
  refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  · rw [Fin.addCases_right]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)

/- **Size of a resultant.** If every coefficient of `f` and of `g` has `ℓ¹` size at most `b`,
the resultant `Res_{m,n}(f, g)` has `ℓ¹` size at most `(m + n)! b ^ (m + n)`. -/
private theorem l1_resultant_le (f g : Polynomial (Polynomial ℤ)) (m n : ℕ) {b : ℤ} (hb : 0 ≤ b)
    (hf : ∀ k, l1 (f.coeff k) ≤ b) (hg : ∀ k, l1 (g.coeff k) ≤ b) :
    l1 (Polynomial.resultant f g m n) ≤ (m + n).factorial * b ^ (m + n) := by
  change l1 (Polynomial.sylvester f g m n).det ≤ _
  apply l1_det_le
  intro i j
  rcases sylvester_entry f g m n i j with ⟨k, hk⟩ | ⟨k, hk⟩ | hk
  · rw [hk]; exact hf k
  · rw [hk]; exact hg k
  · rw [hk, l1_zero]; exact hb

/-! ### Values of Hasse derivatives of a resultant -/

/- The specialization `x ↦ x₀`, `z ↦ h + z₀` from `ℤ[x][z]` to `ℤ[h]`. -/
private noncomputable def shiftHom (x₀ z₀ : ℤ) : Polynomial (Polynomial ℤ) →+* Polynomial ℤ :=
  (Polynomial.compRingHom (Polynomial.X + Polynomial.C z₀)).comp
    (Polynomial.mapRingHom (Polynomial.evalRingHom x₀))

private theorem shiftHom_apply (x₀ z₀ : ℤ) (R : Polynomial (Polynomial ℤ)) :
    shiftHom x₀ z₀ R = (R.map (Polynomial.evalRingHom x₀)).comp (Polynomial.X + Polynomial.C z₀) :=
  rfl

private theorem coeff_shiftHom (x₀ z₀ : ℤ) (R : Polynomial (Polynomial ℤ)) (m : ℕ) :
    (shiftHom x₀ z₀ R).coeff m = ev2 x₀ z₀ (Polynomial.hasseDeriv m R) := by
  rw [shiftHom_apply, ← Polynomial.taylor_apply, Polynomial.taylor_coeff,
    Polynomial.hasseDeriv_map, ev2_apply]

/- **Values of Hasse derivatives of a resultant.** If after the specialization `x ↦ x₀`,
`z ↦ h + z₀` every coefficient of `F` and of `G` has `ℓ¹` size at most `b`, then every Hasse
derivative in `z` of `Res_{m,n}(F, G)` has absolute value at most `(m + n)! b ^ (m + n)` at
`(x₀, z₀)`. -/
private theorem abs_ev2_hasseDeriv_resultant_le (F G : Polynomial (Polynomial (Polynomial ℤ)))
    (m n k : ℕ) (x₀ z₀ : ℤ) {b : ℤ} (hb : 0 ≤ b)
    (hF : ∀ j, l1 (shiftHom x₀ z₀ (F.coeff j)) ≤ b)
    (hG : ∀ j, l1 (shiftHom x₀ z₀ (G.coeff j)) ≤ b) :
    |ev2 x₀ z₀ (Polynomial.hasseDeriv k (Polynomial.resultant F G m n))| ≤
      (m + n).factorial * b ^ (m + n) := by
  rw [← coeff_shiftHom, ← Polynomial.resultant_map_map]
  refine (abs_coeff_le_l1 _ _).trans ?_
  apply l1_resultant_le _ _ _ _ hb
  · intro j
    rw [Polynomial.coeff_map]
    exact hF j
  · intro j
    rw [Polynomial.coeff_map]
    exact hG j

private theorem l1_X_add_C_le (z₀ : ℤ) : l1 (Polynomial.X + Polynomial.C z₀) ≤ 1 + |z₀| := by
  have := l1_add_le Polynomial.X (Polynomial.C z₀)
  rwa [l1_X, l1_C] at this

-- The specialization of a monomial `a x ^ i z ^ l`.
private theorem l1_shiftHom_monomial_le (x₀ z₀ a : ℤ) (i l : ℕ) {B : ℕ} (hx : |x₀| ≤ B)
    (hz : |z₀| ≤ B) :
    l1 (shiftHom x₀ z₀ (Polynomial.monomial l (Polynomial.monomial i a))) ≤
      |a| * ((B : ℤ) + 1) ^ (i + l) := by
  have h : shiftHom x₀ z₀ (Polynomial.monomial l (Polynomial.monomial i a)) =
      Polynomial.C (a * x₀ ^ i) * (Polynomial.X + Polynomial.C z₀) ^ l := by
    rw [shiftHom_apply, Polynomial.map_monomial, Polynomial.coe_evalRingHom,
      Polynomial.eval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.X_pow_comp]
  rw [h]
  refine (l1_mul_le _ _).trans ?_
  rw [l1_C, abs_mul, abs_pow, pow_add]
  have h1 : |x₀| ^ i ≤ ((B : ℤ) + 1) ^ i := pow_le_pow_left₀ (abs_nonneg _) (by linarith) i
  have h2 : l1 ((Polynomial.X + Polynomial.C z₀) ^ l) ≤ ((B : ℤ) + 1) ^ l := by
    refine (l1_pow_le _ _).trans (pow_le_pow_left₀ (l1_nonneg _) ?_ l)
    have := l1_X_add_C_le z₀
    linarith
  have h0 : (0 : ℤ) ≤ |a| := abs_nonneg a
  calc |a| * |x₀| ^ i * l1 ((Polynomial.X + Polynomial.C z₀) ^ l)
      ≤ |a| * ((B : ℤ) + 1) ^ i * ((B : ℤ) + 1) ^ l := by
        have := l1_nonneg ((Polynomial.X + Polynomial.C z₀) ^ l)
        gcongr
    _ = _ := by ring

/-! ### Choosing a prime with few bad points -/

/- The logarithms of distinct primes dividing a nonzero integer `M` add up to at most
`log |M|`. -/
private theorem sum_log_le_log_of_dvd (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {M : ℤ} (hM : M ≠ 0) :
    ∑ p ∈ S.filter (fun p : ℕ => (p : ℤ) ∣ M), Real.log p ≤ Real.log |M| := by
  classical
  set T := S.filter (fun p : ℕ => (p : ℤ) ∣ M)
  have hprod : (∏ p ∈ T, p) ∣ M.natAbs := by
    apply Finset.prod_primes_dvd
    · intro a ha
      exact (hS a (Finset.mem_filter.mp ha).1).prime
    · intro a ha
      exact Int.natCast_dvd.mp (Finset.mem_filter.mp ha).2
  have hle : (∏ p ∈ T, p) ≤ M.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hM) hprod
  have hpos : ∀ p ∈ T, (p : ℝ) ≠ 0 := fun p hp => by
    have := (hS p (Finset.mem_filter.mp hp).1).pos
    positivity
  rw [← Real.log_prod hpos]
  have h1 : (0 : ℝ) < ∏ p ∈ T, (p : ℝ) :=
    Finset.prod_pos fun p hp => by
      have := (hS p (Finset.mem_filter.mp hp).1).pos
      positivity
  apply Real.log_le_log h1
  have : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (M.natAbs : ℝ) := by exact_mod_cast hle
  push_cast at this
  rwa [Nat.cast_natAbs, Int.cast_abs] at this

/- **A prime with few bad points.** Let `S` be a finite set of primes with
`∑ p ∈ S, log p > L`, and let `M a` (for `a ∈ A`) and `N₀` be nonzero integers whose absolute
values have logarithm at most `L`. Then some `p ∈ S` does not divide `N₀` and divides at most
`#A L / (∑ log p - L)` of the `M a`. -/
private theorem exists_prime_few_bad {α : Type*} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (A : Finset α)
    (M : α → ℤ) (hM : ∀ a ∈ A, M a ≠ 0) {N₀ : ℤ} (hN₀ : N₀ ≠ 0) {L : ℝ}
    (hML : ∀ a ∈ A, Real.log |M a| ≤ L) (hN₀L : Real.log |N₀| ≤ L)
    (hΘ : L < ∑ p ∈ S, Real.log p) :
    ∃ p ∈ S, ¬ (p : ℤ) ∣ N₀ ∧ ((A.filter fun a => (p : ℤ) ∣ M a).card : ℝ) *
      (∑ q ∈ S, Real.log q - L) ≤ A.card * L := by
  classical
  set Θ := ∑ p ∈ S, Real.log p
  have hL0 : 0 ≤ L := by
    have : (1 : ℝ) ≤ |(N₀ : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hN₀
    have h2 := Real.log_nonneg this
    linarith
  have hlogpos : ∀ p ∈ S, 0 < Real.log p := fun p hp =>
    Real.log_pos (by exact_mod_cast (hS p hp).one_lt)
  set S₁ := S.filter fun p : ℕ => ¬ (p : ℤ) ∣ N₀
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℤ) ∣ N₀)
    (fun p => Real.log p)
  have hdivN := sum_log_le_log_of_dvd S hS hN₀
  have hS₁ : Θ - L ≤ ∑ p ∈ S₁, Real.log p := by
    have : (∑ p ∈ S.filter (fun p : ℕ => (p : ℤ) ∣ N₀), Real.log p) ≤ L := by
      have h := hdivN
      linarith
    linarith
  by_contra hcon
  push Not at hcon
  have hgt : ∀ p ∈ S₁, (A.card : ℝ) * L <
      ((A.filter fun a => (p : ℤ) ∣ M a).card : ℝ) * (Θ - L) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact hcon p hp.1 hp.2
  have hne : S₁.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS₁
    linarith
  -- weighted count of bad pairs
  have hupper : ∑ p ∈ S₁, Real.log p * ((A.filter fun a => (p : ℤ) ∣ M a).card : ℝ) ≤
      A.card * L := by
    calc ∑ p ∈ S₁, Real.log p * ((A.filter fun a => (p : ℤ) ∣ M a).card : ℝ)
        ≤ ∑ p ∈ S, Real.log p * ((A.filter fun a => (p : ℤ) ∣ M a).card : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro p hp _
          exact mul_nonneg (hlogpos p hp).le (Nat.cast_nonneg _)
      _ = ∑ a ∈ A, ∑ p ∈ S.filter (fun p : ℕ => (p : ℤ) ∣ M a), Real.log p := by
          simp only [Finset.card_filter, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ a ∈ A, L := Finset.sum_le_sum fun a ha =>
          (sum_log_le_log_of_dvd S hS (hM a ha)).trans (hML a ha)
      _ = A.card * L := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlower : (A.card : ℝ) * L * (Θ - L) <
      (∑ p ∈ S₁, Real.log p * ((A.filter fun a => (p : ℤ) ∣ M a).card : ℝ)) * (Θ - L) := by
    calc (A.card : ℝ) * L * (Θ - L) ≤ (A.card : ℝ) * L * ∑ p ∈ S₁, Real.log p :=
          mul_le_mul_of_nonneg_left hS₁ (mul_nonneg (Nat.cast_nonneg _) hL0)
      _ = ∑ p ∈ S₁, Real.log p * ((A.card : ℝ) * L) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ < ∑ p ∈ S₁, Real.log p * (((A.filter fun a => (p : ℤ) ∣ M a).card : ℝ) * (Θ - L)) :=
          Finset.sum_lt_sum_of_nonempty hne fun p hp =>
            mul_lt_mul_of_pos_left (hgt p hp) (hlogpos p (Finset.mem_filter.mp hp).1)
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ => by ring
  have hΘL : 0 < Θ - L := by linarith
  have := lt_of_mul_lt_mul_right hlower hΘL.le
  linarith

/-! ### Zeros of a nonzero polynomial in two variables over a finite field -/

private theorem card_zeros_le {F : Type*} [CommRing F] [IsDomain F] [Fintype F] [DecidableEq F]
    (R : Polynomial (Polynomial F)) (hR : R ≠ 0) {δx δz : ℕ} (hdz : R.natDegree ≤ δz)
    (hdx : ∀ j, (R.coeff j).natDegree ≤ δx) :
    (Finset.univ.filter fun P : F × F =>
      (R.map (Polynomial.evalRingHom P.1)).eval P.2 = 0).card ≤ Fintype.card F * (δx + δz) := by
  classical
  set lc := R.leadingCoeff
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
  -- split the count over the first coordinate
  have hfib : (Finset.univ.filter fun P : F × F =>
      (R.map (Polynomial.evalRingHom P.1)).eval P.2 = 0).card =
      ∑ x : F, (Finset.univ.filter fun z : F =>
        (R.map (Polynomial.evalRingHom x)).eval z = 0).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
  rw [hfib]
  have hbound : ∀ x : F, (Finset.univ.filter fun z : F =>
      (R.map (Polynomial.evalRingHom x)).eval z = 0).card ≤
      δz + (if lc.eval x = 0 then Fintype.card F else 0) := by
    intro x
    by_cases hx : R.map (Polynomial.evalRingHom x) = 0
    · have hl : lc.eval x = 0 := by
        have h1 : (R.map (Polynomial.evalRingHom x)).coeff R.natDegree = 0 := by
          rw [hx, Polynomial.coeff_zero]
        rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h1
        exact h1
      simp only [hl, ↓reduceIte]
      exact le_add_left (Finset.card_le_univ _)
    · refine le_trans ?_ (Nat.le_add_right _ _)
      calc _ ≤ (R.map (Polynomial.evalRingHom x)).natDegree := by
            apply Polynomial.card_le_degree_of_subset_roots
            intro z hz
            rw [Finset.mem_val, Finset.mem_filter] at hz
            exact (Polynomial.mem_roots hx).mpr hz.2
        _ ≤ R.natDegree := Polynomial.natDegree_map_le
        _ ≤ δz := hdz
  calc ∑ x : F, (Finset.univ.filter fun z : F =>
          (R.map (Polynomial.evalRingHom x)).eval z = 0).card
      ≤ ∑ x : F, (δz + (if lc.eval x = 0 then Fintype.card F else 0)) :=
        Finset.sum_le_sum fun x _ => hbound x
    _ = Fintype.card F * δz + (Finset.univ.filter fun x : F => lc.eval x = 0).card *
          Fintype.card F := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card F * δz + δx * Fintype.card F := by
        gcongr
        calc _ ≤ lc.natDegree := by
              apply Polynomial.card_le_degree_of_subset_roots
              intro x hx
              rw [Finset.mem_val, Finset.mem_filter] at hx
              exact (Polynomial.mem_roots hlc).mpr hx.2
          _ ≤ δx := hdx _
    _ = Fintype.card F * (δx + δz) := by ring

/-! ### The order of vanishing in the `z`-direction -/

private theorem ev2_map_hom {S : Type*} [CommRing S] (ψ : ℤ →+* S) (R : Polynomial (Polynomial ℤ))
    (x z : ℤ) :
    ((R.map (Polynomial.mapRingHom ψ)).map (Polynomial.evalRingHom (ψ x))).eval (ψ z) =
      ψ (ev2 x z R) := by
  rw [ev2_apply, Polynomial.map_map, Polynomial.eval_map, Polynomial.eval_map,
    Polynomial.hom_eval₂]
  congr 1
  refine RingHom.ext fun q => ?_
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom,
    Polynomial.eval_map, Polynomial.eval₂_hom]

private theorem exists_hasseDeriv_ne_zero {R : Polynomial (Polynomial ℤ)} {x₀ z₀ : ℤ}
    (h : R.map (Polynomial.evalRingHom x₀) ≠ 0) :
    ∃ m, ev2 x₀ z₀ (Polynomial.hasseDeriv m R) ≠ 0 := by
  have hs : shiftHom x₀ z₀ R ≠ 0 := by
    rw [shiftHom_apply, ← Polynomial.taylor_apply]
    intro h0
    exact h (Polynomial.taylor_injective z₀ (by rw [h0, map_zero]))
  by_contra hcon
  push Not at hcon
  apply hs
  ext m
  rw [coeff_shiftHom, hcon m, Polynomial.coeff_zero]

/- The order of vanishing of `R` in the `z`-direction at `(x₀, z₀)`: the least `m` such that
the `m`-th Hasse derivative in `z` does not vanish there (zero if there is none). -/
private noncomputable def zOrd (R : Polynomial (Polynomial ℤ)) (x₀ z₀ : ℤ) : ℕ := by
  classical
  exact if h : ∃ m, ev2 x₀ z₀ (Polynomial.hasseDeriv m R) ≠ 0 then Nat.find h else 0

private theorem zOrd_spec {R : Polynomial (Polynomial ℤ)} {x₀ z₀ : ℤ}
    (h : R.map (Polynomial.evalRingHom x₀) ≠ 0) :
    ev2 x₀ z₀ (Polynomial.hasseDeriv (zOrd R x₀ z₀) R) ≠ 0 ∧
      ∀ j < zOrd R x₀ z₀, ev2 x₀ z₀ (Polynomial.hasseDeriv j R) = 0 := by
  classical
  have hex := exists_hasseDeriv_ne_zero (z₀ := z₀) h
  have hz : zOrd R x₀ z₀ = Nat.find hex := by
    simp only [zOrd, hex, ↓reduceDIte]
  rw [hz]
  refine ⟨Nat.find_spec hex, fun j hj => ?_⟩
  have := Nat.find_min hex hj
  push Not at this
  exact this

private theorem zOrd_le {R : Polynomial (Polynomial ℤ)} {x₀ z₀ : ℤ}
    (h : R.map (Polynomial.evalRingHom x₀) ≠ 0) : zOrd R x₀ z₀ ≤ R.natDegree := by
  by_contra hlt
  push Not at hlt
  apply (zOrd_spec (z₀ := z₀) h).1
  rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hlt, map_zero]

private theorem zOrd_pos {R : Polynomial (Polynomial ℤ)} {x₀ z₀ : ℤ}
    (h : R.map (Polynomial.evalRingHom x₀) ≠ 0) (h0 : ev2 x₀ z₀ R = 0) : 0 < zOrd R x₀ z₀ := by
  rw [Nat.pos_iff_ne_zero]
  intro hz
  apply (zOrd_spec (z₀ := z₀) h).1
  rw [hz, Polynomial.hasseDeriv_zero']
  exact h0

private theorem derivative_hasseDeriv_pred (R : Polynomial (Polynomial ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.derivative (Polynomial.hasseDeriv (m - 1) R) =
      (m : Polynomial (Polynomial ℤ)) * Polynomial.hasseDeriv m R := by
  have h := congrArg (fun f => f R) (Polynomial.hasseDeriv_comp (R := Polynomial ℤ) 1 (m - 1))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [← Polynomial.hasseDeriv_one', h, Nat.add_sub_cancel' hm, Nat.choose_one_right,
    nsmul_eq_mul]

/-! ### Generic points and points on a line -/

/- `R` as a polynomial over `ℚ[x]`. -/
private noncomputable def toQ (R : Polynomial (Polynomial ℤ)) : Polynomial (Polynomial ℚ) :=
  R.map (Polynomial.mapRingHom (Int.castRingHom ℚ))

/- A point is *generic* for `R` if neither the vertical line through it nor any line of rational
slope through it lies in the zero set of `R`. -/
private def Generic (R : Polynomial (Polynomial ℤ)) (P : ℤ × ℤ) : Prop :=
  R.map (Polynomial.evalRingHom P.1) ≠ 0 ∧
    ∀ ρ : Polynomial ℚ, ρ.natDegree ≤ 1 → ρ.eval (P.1 : ℚ) = P.2 → (toQ R).eval ρ ≠ 0

private theorem eval_eval_toQ (R : Polynomial (Polynomial ℤ)) (ρ : Polynomial ℚ) (x : ℚ) :
    ((toQ R).eval ρ).eval x = ((toQ R).map (Polynomial.evalRingHom x)).eval (ρ.eval x) := by
  have h := Polynomial.hom_eval₂ (toQ R) (RingHom.id _) (Polynomial.evalRingHom x) ρ
  rw [RingHom.comp_id, Polynomial.coe_evalRingHom] at h
  rw [Polynomial.eval_map]
  exact h

private theorem eval_toQ (R : Polynomial (Polynomial ℤ)) (x z : ℤ) :
    ((toQ R).map (Polynomial.evalRingHom (x : ℚ))).eval (z : ℚ) = (ev2 x z R : ℚ) := by
  have := ev2_map_hom (Int.castRingHom ℚ) R x z
  simpa [toQ] using this

private theorem natDegree_eval_toQ_le (R : Polynomial (Polynomial ℤ)) {δx δz : ℕ}
    (hdz : R.natDegree ≤ δz) (hdx : ∀ j, (R.coeff j).natDegree ≤ δx) {ρ : Polynomial ℚ}
    (hρ : ρ.natDegree ≤ 1) : ((toQ R).eval ρ).natDegree ≤ δx + δz := by
  have hdeg : (toQ R).natDegree < δz + 1 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  rw [Finset.mem_range] at hj
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : ((toQ R).coeff j).natDegree ≤ δx := by
    rw [toQ, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans (hdx j)
  have h2 : (ρ ^ j).natDegree ≤ j := Polynomial.natDegree_pow_le.trans (by nlinarith)
  omega

/- **Points on a line.** Let `P₁ ≠ P₂` be integer points with `P₁` generic for `R`. Then at most
`δx + δz` zeros of `R` lie on the line through `P₁` and `P₂`. -/
private theorem card_collinear_le {R : Polynomial (Polynomial ℤ)} {δx δz : ℕ}
    (hdz : R.natDegree ≤ δz)
    (hdx : ∀ j, (R.coeff j).natDegree ≤ δx) {P₁ P₂ : ℤ × ℤ} (hne : P₁ ≠ P₂)
    (hgen : Generic R P₁) (𝒮 : Finset (ℤ × ℤ))
    (h𝒮 : ∀ P ∈ 𝒮, ev2 P.1 P.2 R = 0 ∧
      (P₂.1 - P₁.1) * (P.2 - P₁.2) - (P.1 - P₁.1) * (P₂.2 - P₁.2) = 0) :
    𝒮.card ≤ δx + δz := by
  classical
  by_cases hx : P₁.1 = P₂.1
  · have hz : P₂.2 - P₁.2 ≠ 0 := fun h => hne (Prod.ext hx (by linarith))
    have hcol : ∀ P ∈ 𝒮, P.1 = P₁.1 := by
      intro P hP
      have h := (h𝒮 P hP).2
      rw [hx, sub_self, zero_mul, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h1 | h1
      · linarith
      · exact absurd h1 hz
    have hinj : Set.InjOn Prod.snd (𝒮 : Set (ℤ × ℤ)) := by
      intro P hP Q hQ hPQ
      exact Prod.ext ((hcol P hP).trans (hcol Q hQ).symm) hPQ
    rw [← Finset.card_image_of_injOn hinj]
    calc (𝒮.image Prod.snd).card ≤ (R.map (Polynomial.evalRingHom P₁.1)).natDegree := by
          apply Polynomial.card_le_degree_of_subset_roots
          intro z hz'
          rw [Finset.mem_val, Finset.mem_image] at hz'
          obtain ⟨P, hP, rfl⟩ := hz'
          rw [Polynomial.mem_roots hgen.1, Polynomial.IsRoot.def, ← ev2_apply, ← hcol P hP]
          exact (h𝒮 P hP).1
      _ ≤ R.natDegree := Polynomial.natDegree_map_le
      _ ≤ δx + δz := by omega
  · have hx' : ((P₂.1 : ℚ) - P₁.1) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast Ne.symm hx
    set lam : ℚ := ((P₂.2 : ℚ) - P₁.2) / ((P₂.1 : ℚ) - P₁.1)
    set ρ : Polynomial ℚ := Polynomial.C (P₁.2 : ℚ) +
      Polynomial.C lam * (Polynomial.X - Polynomial.C (P₁.1 : ℚ))
    have hρdeg : ρ.natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hρ1 : ρ.eval (P₁.1 : ℚ) = P₁.2 := by simp [ρ]
    have hs := hgen.2 ρ hρdeg hρ1
    have hρP : ∀ P ∈ 𝒮, ρ.eval (P.1 : ℚ) = P.2 := by
      intro P hP
      have h := (h𝒮 P hP).2
      have hq : ((P₂.1 : ℚ) - P₁.1) * ((P.2 : ℚ) - P₁.2) =
          ((P.1 : ℚ) - P₁.1) * ((P₂.2 : ℚ) - P₁.2) := by
        have : ((P₂.1 - P₁.1) * (P.2 - P₁.2) : ℤ) = (P.1 - P₁.1) * (P₂.2 - P₁.2) := by linarith
        exact_mod_cast this
      simp only [ρ, lam, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X]
      field_simp
      linarith
    have hinj : Set.InjOn (fun P : ℤ × ℤ => (P.1 : ℚ)) (𝒮 : Set (ℤ × ℤ)) := by
      intro P hP Q hQ hPQ
      simp only at hPQ
      have h1 : P.1 = Q.1 := by exact_mod_cast hPQ
      have h2 : (P.2 : ℚ) = Q.2 := by rw [← hρP P hP, ← hρP Q hQ, hPQ]
      exact Prod.ext h1 (by exact_mod_cast h2)
    rw [← Finset.card_image_of_injOn hinj]
    calc (𝒮.image fun P : ℤ × ℤ => (P.1 : ℚ)).card ≤ ((toQ R).eval ρ).natDegree := by
          apply Polynomial.card_le_degree_of_subset_roots
          intro x hx''
          rw [Finset.mem_val, Finset.mem_image] at hx''
          obtain ⟨P, hP, rfl⟩ := hx''
          rw [Polynomial.mem_roots hs, Polynomial.IsRoot.def, eval_eval_toQ, hρP P hP,
            eval_toQ, (h𝒮 P hP).1, Int.cast_zero]
      _ ≤ δx + δz := natDegree_eval_toQ_le R hdz hdx hρdeg

/- **A residue class of zeros of equal order lies on a line.** Let the points of `𝒮` lie in the
box `[-B, B] ^ 2` with `8 B ^ 2 < p ^ 3`, be congruent modulo the prime `p` to a generic point
`P₁ ∈ 𝒮`, and have all Hasse derivatives of `R` of order below `m ≥ 1` vanishing, where
`p ∤ m · ∂ᵐR(P₁)`. Then `𝒮` has at most `δx + δz` points. -/
private theorem card_class_le {R : Polynomial (Polynomial ℤ)} {δx δz : ℕ} (hdz : R.natDegree ≤ δz)
    (hdx : ∀ j, (R.coeff j).natDegree ≤ δx) {p : ℕ} (hp : p.Prime) {B : ℕ}
    (hpB : 8 * (B : ℤ) ^ 2 < (p : ℤ) ^ 3) {m : ℕ} (hm : 1 ≤ m) (𝒮 : Finset (ℤ × ℤ))
    {P₁ : ℤ × ℤ} (hP₁ : P₁ ∈ 𝒮) (hgen : Generic R P₁)
    (hgood : ¬ (p : ℤ) ∣ m * ev2 P₁.1 P₁.2 (Polynomial.hasseDeriv m R))
    (h𝒮 : ∀ P ∈ 𝒮, |P.1| ≤ B ∧ |P.2| ≤ B ∧
      (∀ j < m, ev2 P.1 P.2 (Polynomial.hasseDeriv j R) = 0) ∧
      (p : ℤ) ∣ P.1 - P₁.1 ∧ (p : ℤ) ∣ P.2 - P₁.2) :
    𝒮.card ≤ δx + δz := by
  classical
  have hmδ : m ≤ δz := by
    by_contra hlt
    push Not at hlt
    apply hgood
    rw [Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ (by omega), map_zero, mul_zero]
    exact dvd_zero _
  by_cases hsing : ∀ P ∈ 𝒮, P = P₁
  · calc 𝒮.card ≤ 1 :=
          Finset.card_le_one.mpr fun a ha b hb => (hsing a ha).trans (hsing b hb).symm
      _ ≤ δx + δz := by omega
  · push Not at hsing
    obtain ⟨P₂, hP₂, hne⟩ := hsing
    have hR0 : ∀ P ∈ 𝒮, ev2 P.1 P.2 R = 0 := fun P hP => by
      have := (h𝒮 P hP).2.2.1 0 (by omega)
      rwa [Polynomial.hasseDeriv_zero'] at this
    have hQ : ∀ P ∈ 𝒮, ev2 P.1 P.2 (Polynomial.hasseDeriv (m - 1) R) = 0 := fun P hP =>
      (h𝒮 P hP).2.2.1 (m - 1) (by omega)
    have hr : ¬ (p : ℤ) ∣
        ev2 P₁.1 P₁.2 (Polynomial.derivative (Polynomial.hasseDeriv (m - 1) R)) := by
      rw [derivative_hasseDeriv_pred R hm, map_mul, map_natCast]
      exact hgood
    apply card_collinear_le hdz hdx (Ne.symm hne) hgen 𝒮
    intro P hP
    refine ⟨hR0 P hP, ?_⟩
    obtain ⟨hx1, hz1, -, -, -⟩ := h𝒮 P₁ hP₁
    obtain ⟨hx2, hz2, -, hpx2, hpz2⟩ := h𝒮 P₂ hP₂
    obtain ⟨hx3, hz3, -, hpx3, hpz3⟩ := h𝒮 P hP
    apply collinear_of_lt hp _ (hQ P₁ hP₁) (hQ P₂ hP₂) (hQ P hP) hpx2 hpz2 hpx3 hpz3 hr
    rw [abs_le] at hx1 hz1 hx2 hz2 hx3 hz3
    have ha : |(P₂.1 - P₁.1) * (P.2 - P₁.2)| ≤ 2 * B * (2 * B) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    have hb : |(P.1 - P₁.1) * (P₂.2 - P₁.2)| ≤ 2 * B * (2 * B) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
    calc |(P₂.1 - P₁.1) * (P.2 - P₁.2) - (P.1 - P₁.1) * (P₂.2 - P₁.2)|
        ≤ |(P₂.1 - P₁.1) * (P.2 - P₁.2)| + |(P.1 - P₁.1) * (P₂.2 - P₁.2)| := abs_sub _ _
      _ ≤ 2 * B * (2 * B) + 2 * B * (2 * B) := add_le_add ha hb
      _ = 8 * (B : ℤ) ^ 2 := by ring
      _ < (p : ℤ) ^ 3 := hpB

/-! ### Generic zeros of a plane curve in a box -/

/- **Generic zeros, for a fixed prime.** For a prime `p > δz` with `8 B ^ 2 < p ^ 3` not dividing
`R(Q₀)`, the generic zeros of `R` in the box `[-B, B] ^ 2` number at most
`δz p (δx + δz) ^ 2` plus the number of those at which `p` divides the first nonvanishing Hasse
derivative. -/
private theorem card_generic_le_of_prime {R : Polynomial (Polynomial ℤ)} {δx δz : ℕ}
    (hdz : R.natDegree ≤ δz) (hdx : ∀ j, (R.coeff j).natDegree ≤ δx) {p : ℕ} (hp : p.Prime)
    (hpδ : δz < p) {B : ℕ} (hpB : 8 * (B : ℤ) ^ 2 < (p : ℤ) ^ 3) {Q₀ : ℤ × ℤ}
    (hQ₀ : ¬ (p : ℤ) ∣ ev2 Q₀.1 Q₀.2 R) (𝒢 : Finset (ℤ × ℤ))
    (h𝒢 : ∀ P ∈ 𝒢, |P.1| ≤ B ∧ |P.2| ≤ B ∧ ev2 P.1 P.2 R = 0 ∧ Generic R P) :
    𝒢.card ≤ δz * (p * (δx + δz)) * (δx + δz) +
      (𝒢.filter fun P =>
        (p : ℤ) ∣ ev2 P.1 P.2 (Polynomial.hasseDeriv (zOrd R P.1 P.2) R)).card := by
  classical
  have : Fact p.Prime := Fact.mk hp
  obtain ⟨Rb, hRbdef⟩ : ∃ Rb : Polynomial (Polynomial (ZMod p)),
      Rb = R.map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) := ⟨_, rfl⟩
  have hev : ∀ x z : ℤ, (Rb.map (Polynomial.evalRingHom (x : ZMod p))).eval (z : ZMod p) =
      ((ev2 x z R : ℤ) : ZMod p) := by
    intro x z
    have := ev2_map_hom (Int.castRingHom (ZMod p)) R x z
    simp only [Int.coe_castRingHom] at this
    rw [hRbdef]
    exact this
  have hRb : Rb ≠ 0 := by
    intro h0
    apply hQ₀
    have := hev Q₀.1 Q₀.2
    rw [h0, Polynomial.map_zero, Polynomial.eval_zero] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this.symm
  have hRbz : Rb.natDegree ≤ δz := by
    rw [hRbdef]
    exact Polynomial.natDegree_map_le.trans hdz
  have hRbx : ∀ j, (Rb.coeff j).natDegree ≤ δx := fun j => by
    rw [hRbdef, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    exact Polynomial.natDegree_map_le.trans (hdx j)
  set Z := Finset.univ.filter fun Q : ZMod p × ZMod p =>
    (Rb.map (Polynomial.evalRingHom Q.1)).eval Q.2 = 0 with hZdef
  have hZ : Z.card ≤ p * (δx + δz) := by
    have := card_zeros_le Rb hRb hRbz hRbx
    rwa [ZMod.card] at this
  set M : ℤ × ℤ → ℤ := fun P => ev2 P.1 P.2 (Polynomial.hasseDeriv (zOrd R P.1 P.2) R)
    with hMdef
  set Good := 𝒢.filter fun P => ¬ (p : ℤ) ∣ M P
  have hsplit := Finset.card_filter_add_card_filter_not (s := 𝒢) (fun P => (p : ℤ) ∣ M P)
  set f : ℤ × ℤ → ℕ × (ZMod p × ZMod p) :=
    fun P => (zOrd R P.1 P.2, ((P.1 : ZMod p), (P.2 : ZMod p)))
  set t := Finset.Icc 1 δz ×ˢ Z
  have hmaps : ∀ P ∈ Good, f P ∈ t := by
    intro P hP
    obtain ⟨-, -, hR0, hgen⟩ := h𝒢 P (Finset.mem_filter.mp hP).1
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨zOrd_pos hgen.1 hR0,
      (zOrd_le hgen.1).trans hdz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    change (Rb.map (Polynomial.evalRingHom (P.1 : ZMod p))).eval (P.2 : ZMod p) = 0
    rw [hev, hR0, Int.cast_zero]
  have hfib : ∀ b ∈ t, (Good.filter fun P => f P = b).card ≤ δx + δz := by
    intro b hb
    by_cases hne : (Good.filter fun P => f P = b).Nonempty
    · obtain ⟨P₁, hP₁⟩ := hne
      rw [Finset.mem_filter] at hP₁
      obtain ⟨hP₁G, hfP₁⟩ := hP₁
      have hP₁𝒢 := (Finset.mem_filter.mp hP₁G).1
      obtain ⟨-, -, hR0₁, hgen₁⟩ := h𝒢 P₁ hP₁𝒢
      set m := zOrd R P₁.1 P₁.2
      have hm1 : 1 ≤ m := zOrd_pos hgen₁.1 hR0₁
      have hmδ : m ≤ δz := (zOrd_le hgen₁.1).trans hdz
      refine le_trans (Finset.card_le_card (t := 𝒢.filter fun P => f P = b) ?_) ?_
      · intro P hP
        rw [Finset.mem_filter] at hP ⊢
        exact ⟨(Finset.mem_filter.mp hP.1).1, hP.2⟩
      · apply card_class_le hdz hdx hp hpB hm1 _ (P₁ := P₁)
          (Finset.mem_filter.mpr ⟨hP₁𝒢, hfP₁⟩) hgen₁
        · intro hdvd
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h1 | h1
          · have h2 : p ∣ m := Int.natCast_dvd_natCast.mp h1
            have := Nat.le_of_dvd hm1 h2
            omega
          · exact (Finset.mem_filter.mp hP₁G).2 h1
        · intro P hP
          rw [Finset.mem_filter] at hP
          obtain ⟨hP𝒢, hfP⟩ := hP
          obtain ⟨hxB, hzB, -, hgen⟩ := h𝒢 P hP𝒢
          have hfeq : f P = f P₁ := hfP.trans hfP₁.symm
          simp only [f, Prod.mk.injEq] at hfeq
          obtain ⟨hord, hxe, hze⟩ := hfeq
          refine ⟨hxB, hzB, fun j hj => ?_, ?_, ?_⟩
          · exact (zOrd_spec hgen.1).2 j (by rw [hord]; exact hj)
          · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hxe.symm
          · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hze.symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hGood : Good.card ≤ (δx + δz) * t.card :=
    Finset.card_le_mul_card_image_of_maps_to hmaps (δx + δz) hfib
  have ht : t.card ≤ δz * (p * (δx + δz)) := by
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_left _ hZ
  have := Nat.mul_le_mul_left (δx + δz) ht
  have hG' : Good.card ≤ δz * (p * (δx + δz)) * (δx + δz) := by
    calc Good.card ≤ (δx + δz) * t.card := hGood
      _ ≤ (δx + δz) * (δz * (p * (δx + δz))) := this
      _ = _ := by ring
  have hbad : (𝒢.filter fun P => (p : ℤ) ∣ M P).card = (𝒢.filter fun P =>
      (p : ℤ) ∣ ev2 P.1 P.2 (Polynomial.hasseDeriv (zOrd R P.1 P.2) R)).card := rfl
  linarith

/- **Generic zeros in a box.** Let `R` have `z`-degree at most `δz` and `x`-degree at most `δx`,
let `𝒢` be a finite set of generic zeros of `R` in the box `[-B, B] ^ 2`, and let `P₀ > δz` with
`8 B ^ 2 < P₀ ^ 3`. If the first nonvanishing Hasse derivative values of `R` at the points of `𝒢`
and the value `R(Q₀) ≠ 0` all have logarithm of absolute value at most `L`, and the primes in
`(P₀, 4 P₀]` have `∑ log p > 3 L`, then `#𝒢 ≤ 8 P₀ δz (δx + δz) ^ 2`. -/
private theorem card_generic_zeros_le {R : Polynomial (Polynomial ℤ)} {δx δz : ℕ}
    (hdz : R.natDegree ≤ δz) (hdx : ∀ j, (R.coeff j).natDegree ≤ δx) {B P₀ : ℕ}
    (hP₀δ : δz < P₀) (hP₀B : 8 * (B : ℤ) ^ 2 < (P₀ : ℤ) ^ 3) (𝒢 : Finset (ℤ × ℤ))
    (h𝒢 : ∀ P ∈ 𝒢, |P.1| ≤ B ∧ |P.2| ≤ B ∧ ev2 P.1 P.2 R = 0 ∧ Generic R P) {L : ℝ}
    (hL : ∀ P ∈ 𝒢, Real.log |(ev2 P.1 P.2 (Polynomial.hasseDeriv (zOrd R P.1 P.2) R) : ℝ)| ≤ L)
    (Q₀ : ℤ × ℤ) (hQ₀ : ev2 Q₀.1 Q₀.2 R ≠ 0) (hQ₀L : Real.log |(ev2 Q₀.1 Q₀.2 R : ℝ)| ≤ L)
    (hΘ : 3 * L < ∑ p ∈ (Finset.Ioc P₀ (4 * P₀)).filter Nat.Prime, Real.log p) :
    (𝒢.card : ℝ) ≤ 8 * P₀ * δz * (δx + δz) ^ 2 := by
  classical
  set S := (Finset.Ioc P₀ (4 * P₀)).filter Nat.Prime
  set Θ := ∑ p ∈ S, Real.log p
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hL0 : 0 ≤ L := by
    have h1 : (1 : ℝ) ≤ |(ev2 Q₀.1 Q₀.2 R : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hQ₀
    linarith [Real.log_nonneg h1]
  set M : ℤ × ℤ → ℤ := fun P => ev2 P.1 P.2 (Polynomial.hasseDeriv (zOrd R P.1 P.2) R)
  have hM : ∀ P ∈ 𝒢, M P ≠ 0 := fun P hP => (zOrd_spec (h𝒢 P hP).2.2.2.1).1
  obtain ⟨p, hpS, hpQ, hbad⟩ := exists_prime_few_bad S hS 𝒢 M hM hQ₀
    (fun P hP => by simpa [M] using hL P hP) (by simpa using hQ₀L) (by linarith)
  have hpP := Finset.mem_filter.mp hpS
  have hpI := Finset.mem_Ioc.mp hpP.1
  have hpB : 8 * (B : ℤ) ^ 2 < (p : ℤ) ^ 3 := by
    have : (P₀ : ℤ) ^ 3 ≤ (p : ℤ) ^ 3 := by
      have : (P₀ : ℤ) ≤ p := by exact_mod_cast hpI.1.le
      exact pow_le_pow_left₀ (by positivity) this 3
    linarith
  have hdet := card_generic_le_of_prime hdz hdx hpP.2 (by omega) hpB hpQ 𝒢 h𝒢
  set nb := ((𝒢.filter fun P => (p : ℤ) ∣ M P).card : ℝ)
  have hnb : nb ≤ 𝒢.card / 2 := by
    have hΘL : 0 < Θ - L := by linarith
    have h1 : nb * (Θ - L) ≤ 𝒢.card * ((Θ - L) / 2) := by
      calc nb * (Θ - L) ≤ 𝒢.card * L := hbad
        _ ≤ 𝒢.card * ((Θ - L) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h2 : nb * (Θ - L) ≤ (𝒢.card / 2) * (Θ - L) := by linarith
    exact le_of_mul_le_mul_right h2 hΘL
  have hdet' : (𝒢.card : ℝ) ≤ δz * (p * (δx + δz)) * (δx + δz) + nb := by
    have h : ((𝒢.card : ℕ) : ℝ) ≤ ((δz * (p * (δx + δz)) * (δx + δz) +
        (𝒢.filter fun P => (p : ℤ) ∣ M P).card : ℕ) : ℝ) := by exact_mod_cast hdet
    push_cast at h
    exact h
  have hp4 : (p : ℝ) ≤ 4 * P₀ := by exact_mod_cast hpI.2
  have hpos : (0 : ℝ) ≤ δz * (δx + δz) * (δx + δz) := by positivity
  nlinarith

/-! ### Points of the surface over a line of the plane -/

/- The polynomial `h(t) = (x₁ + t a) ^ d + (z₁ + t e) ^ d - c`. -/
private noncomputable def lineH (d : ℕ) (c x₁ z₁ a e : ℤ) : Polynomial ℤ :=
  (Polynomial.C x₁ + Polynomial.C a * Polynomial.X) ^ d +
    (Polynomial.C z₁ + Polynomial.C e * Polynomial.X) ^ d - Polynomial.C c

private theorem eval_lineH (d : ℕ) (c x₁ z₁ a e t : ℤ) :
    (lineH d c x₁ z₁ a e).eval t = (x₁ + t * a) ^ d + (z₁ + t * e) ^ d - c := by
  simp only [lineH, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
  ring

private theorem natDegree_lin_le (u v : ℤ) :
    (Polynomial.C u + Polynomial.C v * Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

private theorem natDegree_lineH_le (d : ℕ) (c x₁ z₁ a e : ℤ) :
    (lineH d c x₁ z₁ a e).natDegree ≤ d := by
  have h1 : ((Polynomial.C x₁ + Polynomial.C a * Polynomial.X) ^ d).natDegree ≤ d := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have := natDegree_lin_le x₁ a
    nlinarith
  have h2 : ((Polynomial.C z₁ + Polynomial.C e * Polynomial.X) ^ d).natDegree ≤ d := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have := natDegree_lin_le z₁ e
    nlinarith
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)) (by simp))

-- The coefficient of `t ^ d` in `h` is `a ^ d + e ^ d`.
private theorem coeff_lineH (d : ℕ) (hd : 1 ≤ d) (c x₁ z₁ a e : ℤ) :
    (lineH d c x₁ z₁ a e).coeff d = a ^ d + e ^ d := by
  have hl : ∀ u v : ℤ,
      ((Polynomial.C u + Polynomial.C v * Polynomial.X) ^ d).coeff d = v ^ d := by
    intro u v
    have h := coeff_lin_pow u v d d
    simpa using h
  rw [lineH, Polynomial.coeff_sub, Polynomial.coeff_add, hl, hl, Polynomial.coeff_C]
  simp only [show d ≠ 0 by omega, ↓reduceIte, sub_zero]

/- **Collinear points over a line.** Let `d = 4 m` and let `c` not be a `d`-th power. Points
`(t, y)` with `y > 0` and `y ^ d = h(t)`, collinear with two distinct points, number at most `d`. -/
private theorem card_line_collinear_le {m : ℕ} (hm : 0 < m) {c : ℤ}
    (hc : ∀ n : ℕ, (n : ℤ) ^ (4 * m) ≠ c) {x₁ z₁ a e : ℤ} (hae : a ≠ 0 ∨ e ≠ 0)
    {Q₁ Q₂ : ℤ × ℤ} (hne : Q₁ ≠ Q₂) (𝒮 : Finset (ℤ × ℤ))
    (h𝒮 : ∀ Q ∈ 𝒮, Q.2 ^ (4 * m) = (x₁ + Q.1 * a) ^ (4 * m) + (z₁ + Q.1 * e) ^ (4 * m) - c ∧
      0 < Q.2 ∧ (Q₂.1 - Q₁.1) * (Q.2 - Q₁.2) - (Q.1 - Q₁.1) * (Q₂.2 - Q₁.2) = 0) :
    𝒮.card ≤ 4 * m := by
  classical
  set d := 4 * m with hd
  have hd1 : 1 ≤ d := by omega
  have hev : Even d := ⟨2 * m, by omega⟩
  by_cases ht : Q₂.1 - Q₁.1 = 0
  · have hy : Q₂.2 - Q₁.2 ≠ 0 := fun h => hne (Prod.ext (by linarith) (by linarith))
    have hcol : ∀ Q ∈ 𝒮, Q.1 = Q₁.1 := by
      intro Q hQ
      have h := (h𝒮 Q hQ).2.2
      rw [ht, zero_mul, zero_sub, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with h1 | h1
      · linarith
      · exact absurd h1 hy
    calc 𝒮.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun Q hQ Q' hQ' => ?_
          have h1 := hcol Q hQ
          have h2 := hcol Q' hQ'
          obtain ⟨hQe, hQp, -⟩ := h𝒮 Q hQ
          obtain ⟨hQ'e, hQ'p, -⟩ := h𝒮 Q' hQ'
          have hpow : Q.2 ^ d = Q'.2 ^ d := by rw [hQe, hQ'e, h1, h2]
          have := (pow_left_inj₀ hQp.le hQ'p.le (by omega : d ≠ 0)).mp hpow
          exact Prod.ext (h1.trans h2.symm) this
      _ ≤ d := hd1
  · set Δt := Q₂.1 - Q₁.1
    set Δy := Q₂.2 - Q₁.2
    set f : Polynomial ℤ := (Polynomial.C (Δt * Q₁.2 - Δy * Q₁.1) + Polynomial.C Δy *
      Polynomial.X) ^ d - Polynomial.C (Δt ^ d) * lineH d c x₁ z₁ a e
    have hfeval : ∀ t : ℤ, f.eval t = (Δt * Q₁.2 + Δy * (t - Q₁.1)) ^ d -
        Δt ^ d * ((x₁ + t * a) ^ d + (z₁ + t * e) ^ d - c) := by
      intro t
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, eval_lineH]
      ring
    -- the `y`-coordinate of a collinear point is determined by its `t`-coordinate
    have hyQ : ∀ Q ∈ 𝒮, Δt * Q.2 = Δt * Q₁.2 + Δy * (Q.1 - Q₁.1) := by
      intro Q hQ
      have h := (h𝒮 Q hQ).2.2
      linarith
    have hroot : ∀ Q ∈ 𝒮, f.eval Q.1 = 0 := by
      intro Q hQ
      rw [hfeval, ← hyQ Q hQ, mul_pow, ← (h𝒮 Q hQ).1]
      ring
    have hf0 : f ≠ 0 := by
      intro hf
      obtain ⟨n, hn⟩ := exists_pow_eq_of_line_four_mul hm (c := c) (x := x₁ + Q₁.1 * a) (y := Q₁.2)
        (z := z₁ + Q₁.1 * e) (a := Δt * a) (b := Δy) (e := Δt * e)
        (by
          rcases hae with h | h
          · exact Or.inl (mul_ne_zero ht h)
          · exact Or.inr (Or.inr (mul_ne_zero ht h)))
        (fun u => by
          rw [← hd]
          have h1 := hfeval (Q₁.1 + u * Δt)
          rw [hf, Polynomial.eval_zero] at h1
          have hb : Δt * Q₁.2 + Δy * (Q₁.1 + u * Δt - Q₁.1) = Δt * (Q₁.2 + u * Δy) := by ring
          rw [hb, mul_pow] at h1
          have h2 : Δt ^ d * ((Q₁.2 + u * Δy) ^ d -
              ((x₁ + (Q₁.1 + u * Δt) * a) ^ d + (z₁ + (Q₁.1 + u * Δt) * e) ^ d - c)) = 0 := by
            linear_combination (-1 : ℤ) * h1
          have hΔ : Δt ^ d ≠ 0 := pow_ne_zero _ ht
          have h3 := (mul_eq_zero.mp h2).resolve_left hΔ
          have hx : x₁ + Q₁.1 * a + u * (Δt * a) = x₁ + (Q₁.1 + u * Δt) * a := by ring
          have hz : z₁ + Q₁.1 * e + u * (Δt * e) = z₁ + (Q₁.1 + u * Δt) * e := by ring
          rw [hx, hz, show Q₁.2 + u * Δy = Q₁.2 + u * Δy from rfl]
          linear_combination (-1 : ℤ) * h3)
      exact hc n hn
    have hfdeg : f.natDegree ≤ d := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · refine Polynomial.natDegree_pow_le.trans ?_
        have := natDegree_lin_le (Δt * Q₁.2 - Δy * Q₁.1) Δy
        nlinarith
      · refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact natDegree_lineH_le d c x₁ z₁ a e
    have hinj : Set.InjOn Prod.fst (𝒮 : Set (ℤ × ℤ)) := by
      intro Q hQ Q' hQ' hQQ
      have h1 := hyQ Q hQ
      have h2 := hyQ Q' hQ'
      rw [hQQ] at h1
      have : Δt * Q.2 = Δt * Q'.2 := by rw [h1, h2]
      exact Prod.ext hQQ (mul_left_cancel₀ ht this)
    rw [← Finset.card_image_of_injOn hinj]
    calc (𝒮.image Prod.fst).card ≤ f.natDegree := by
          apply Polynomial.card_le_degree_of_subset_roots
          intro t htm
          rw [Finset.mem_val, Finset.mem_image] at htm
          obtain ⟨Q, hQ, rfl⟩ := htm
          exact (Polynomial.mem_roots hf0).mpr (hroot Q hQ)
      _ ≤ d := hfdeg

/- The plane curve `y ^ d = h(t)` as a polynomial in `y` over `ℤ[t]`. -/
private noncomputable def lineQ (d : ℕ) (c x₁ z₁ a e : ℤ) : Polynomial (Polynomial ℤ) :=
  Polynomial.X ^ d - Polynomial.C (lineH d c x₁ z₁ a e)

private theorem ev2_lineQ (d : ℕ) (c x₁ z₁ a e t y : ℤ) :
    ev2 t y (lineQ d c x₁ z₁ a e) = y ^ d - ((x₁ + t * a) ^ d + (z₁ + t * e) ^ d - c) := by
  rw [lineQ, ev2_apply, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.coe_evalRingHom, eval_lineH]

/- **Points of the surface over a line.** Let `d = 4 m`, let `c` not be a `d`-th power, and let
`p > d` be a prime with `4 T B < p ^ 3`. The points `(t, y)` with `|t| ≤ T`, `0 < y ≤ B` and
`y ^ d = (x₁ + t a) ^ d + (z₁ + t e) ^ d - c` number at most `d (2 d p) + d ⌊B / p⌋`. -/
private theorem card_over_line_le {m : ℕ} (hm : 0 < m) {c : ℤ} (hc : ∀ n : ℕ, (n : ℤ) ^ (4 * m) ≠ c)
    {x₁ z₁ a e : ℤ} (hae : a ≠ 0 ∨ e ≠ 0) {p : ℕ} (hp : p.Prime) (hpd : 4 * m < p)
    {T B : ℕ} (hpTB : 4 * (T : ℤ) * B < (p : ℤ) ^ 3) (𝒮 : Finset (ℤ × ℤ))
    (h𝒮 : ∀ Q ∈ 𝒮, |Q.1| ≤ T ∧ 0 < Q.2 ∧ Q.2 ≤ B ∧
      Q.2 ^ (4 * m) = (x₁ + Q.1 * a) ^ (4 * m) + (z₁ + Q.1 * e) ^ (4 * m) - c) :
    𝒮.card ≤ 4 * m * (p * (4 * m + 4 * m)) + 4 * m * (B / p) := by
  classical
  have : Fact p.Prime := Fact.mk hp
  set d := 4 * m with hd
  have hd1 : 1 ≤ d := by omega
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hsplit := Finset.card_filter_add_card_filter_not (s := 𝒮) (fun Q => (p : ℤ) ∣ Q.2)
  -- points with `p ∣ y`
  have hcard₂ : (𝒮.filter fun Q => (p : ℤ) ∣ Q.2).card ≤ d * (B / p) := by
    have hmaps : ∀ Q ∈ 𝒮.filter (fun Q => (p : ℤ) ∣ Q.2),
        Q.2 / (p : ℤ) ∈ Finset.Icc (1 : ℤ) ((B / p : ℕ) : ℤ) := by
      intro Q hQ
      rw [Finset.mem_filter] at hQ
      obtain ⟨-, hy0, hyB, -⟩ := h𝒮 Q hQ.1
      obtain ⟨k, hk⟩ := hQ.2
      rw [Finset.mem_Icc, hk, Int.mul_ediv_cancel_left _ hp0.ne']
      have hk1 : 0 < k := by
        by_contra h
        push Not at h
        nlinarith
      refine ⟨hk1, ?_⟩
      have hkB : k * p ≤ B := by nlinarith
      have : (k.toNat * p : ℕ) ≤ B := by
        have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk1.le
        exact_mod_cast (by rw [this]; linarith : ((k.toNat : ℕ) : ℤ) * p ≤ B)
      have h2 : k.toNat ≤ B / p := (Nat.le_div_iff_mul_le hp.pos).mpr this
      have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk1.le
      rw [← this]
      exact_mod_cast h2
    have hfib : ∀ k ∈ Finset.Icc (1 : ℤ) ((B / p : ℕ) : ℤ),
        ((𝒮.filter fun Q => (p : ℤ) ∣ Q.2).filter fun Q => Q.2 / (p : ℤ) = k).card ≤ d := by
      intro k _
      set F := (𝒮.filter fun Q => (p : ℤ) ∣ Q.2).filter fun Q => Q.2 / (p : ℤ) = k
      have hy : ∀ Q ∈ F, Q.2 = p * k := by
        intro Q hQ
        rw [Finset.mem_filter, Finset.mem_filter] at hQ
        obtain ⟨⟨-, hdvd⟩, hk⟩ := hQ
        rw [← hk]
        exact (Int.mul_ediv_cancel' hdvd).symm
      set g : Polynomial ℤ := lineH d c x₁ z₁ a e - Polynomial.C ((p * k) ^ d)
      have hg0 : g ≠ 0 := by
        intro h0
        have h1 := congrArg (fun q => q.coeff d) h0
        simp only [g, Polynomial.coeff_sub, coeff_lineH d hd1, Polynomial.coeff_C,
          show d ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
        have hev : Even d := ⟨2 * m, by omega⟩
        rcases hae with ha | he
        · have : 0 < a ^ d := hev.pow_pos ha
          have : 0 ≤ e ^ d := hev.pow_nonneg e
          linarith
        · have : 0 < e ^ d := hev.pow_pos he
          have : 0 ≤ a ^ d := hev.pow_nonneg a
          linarith
      have hinj : Set.InjOn Prod.fst (F : Set (ℤ × ℤ)) := by
        intro Q hQ Q' hQ' h
        exact Prod.ext h ((hy Q hQ).trans (hy Q' hQ').symm)
      rw [← Finset.card_image_of_injOn hinj]
      calc (F.image Prod.fst).card ≤ g.natDegree := by
            apply Polynomial.card_le_degree_of_subset_roots
            intro t ht
            rw [Finset.mem_val, Finset.mem_image] at ht
            obtain ⟨Q, hQ, rfl⟩ := ht
            rw [Polynomial.mem_roots hg0, Polynomial.IsRoot.def]
            have hQ𝒮 := (Finset.mem_filter.mp (Finset.mem_filter.mp hQ).1).1
            simp only [g, Polynomial.eval_sub, eval_lineH, Polynomial.eval_C]
            rw [← hy Q hQ, ← (h𝒮 Q hQ𝒮).2.2.2]
            ring
        _ ≤ d := (Polynomial.natDegree_sub_le _ _).trans
            (max_le (natDegree_lineH_le d c x₁ z₁ a e)
              (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
    have := Finset.card_le_mul_card_image_of_maps_to hmaps d hfib
    rwa [Int.card_Icc, show ((B / p : ℕ) : ℤ) + 1 - 1 = ((B / p : ℕ) : ℤ) by ring,
      Int.toNat_natCast] at this
  -- points with `p ∤ y`
  obtain ⟨Qb, hQbdef⟩ : ∃ Qb : Polynomial (Polynomial (ZMod p)),
      Qb = (lineQ d c x₁ z₁ a e).map (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) :=
    ⟨_, rfl⟩
  have hev : ∀ t y : ℤ, (Qb.map (Polynomial.evalRingHom (t : ZMod p))).eval (y : ZMod p) =
      ((ev2 t y (lineQ d c x₁ z₁ a e) : ℤ) : ZMod p) := by
    intro t y
    have := ev2_map_hom (Int.castRingHom (ZMod p)) (lineQ d c x₁ z₁ a e) t y
    simp only [Int.coe_castRingHom] at this
    rw [hQbdef]
    exact this
  have hlead : (lineQ d c x₁ z₁ a e).coeff d = 1 := by
    rw [lineQ, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C]
    simp [show d ≠ 0 by omega]
  have hQb0 : Qb ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff d) h0
    simp only [hQbdef, Polynomial.coeff_map, hlead, map_one, Polynomial.coeff_zero] at h1
    exact one_ne_zero h1
  have hQbz : Qb.natDegree ≤ d := by
    rw [hQbdef]
    refine Polynomial.natDegree_map_le.trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_X_pow_le d)
  have hQbx : ∀ j, (Qb.coeff j).natDegree ≤ d := by
    intro j
    rw [hQbdef, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
    refine Polynomial.natDegree_map_le.trans ?_
    rw [lineQ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · split_ifs
      · exact natDegree_lineH_le d c x₁ z₁ a e
      · simp
  set Z := Finset.univ.filter fun P : ZMod p × ZMod p =>
    (Qb.map (Polynomial.evalRingHom P.1)).eval P.2 = 0
  have hZ : Z.card ≤ p * (d + d) := by
    have := card_zeros_le Qb hQb0 hQbz hQbx
    rwa [ZMod.card] at this
  have hcard₁ : (𝒮.filter fun Q => ¬ (p : ℤ) ∣ Q.2).card ≤ d * Z.card := by
    have hmaps : ∀ Q ∈ 𝒮.filter (fun Q => ¬ (p : ℤ) ∣ Q.2),
        ((Q.1 : ZMod p), (Q.2 : ZMod p)) ∈ Z := by
      intro Q hQ
      have hQ𝒮 := (Finset.mem_filter.mp hQ).1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      change (Qb.map (Polynomial.evalRingHom (Q.1 : ZMod p))).eval (Q.2 : ZMod p) = 0
      rw [hev, ev2_lineQ, (h𝒮 Q hQ𝒮).2.2.2, sub_self, Int.cast_zero]
    refine Finset.card_le_mul_card_image_of_maps_to hmaps d fun b _ => ?_
    set F := (𝒮.filter fun Q => ¬ (p : ℤ) ∣ Q.2).filter
      fun Q => ((Q.1 : ZMod p), (Q.2 : ZMod p)) = b
    by_cases hne : F.Nonempty
    · obtain ⟨Q₁, hQ₁⟩ := hne
      by_cases hsing : ∀ Q ∈ F, Q = Q₁
      · calc F.card ≤ 1 :=
              Finset.card_le_one.mpr fun u hu v hv => (hsing u hu).trans (hsing v hv).symm
          _ ≤ d := hd1
      · push Not at hsing
        obtain ⟨Q₂, hQ₂, hne₂⟩ := hsing
        have hmemF : ∀ Q ∈ F, Q ∈ 𝒮 ∧ ¬ (p : ℤ) ∣ Q.2 ∧
            ((Q.1 : ZMod p), (Q.2 : ZMod p)) = b := by
          intro Q hQ
          rw [Finset.mem_filter, Finset.mem_filter] at hQ
          exact ⟨hQ.1.1, hQ.1.2, hQ.2⟩
        obtain ⟨hQ₁𝒮, hQ₁p, hQ₁b⟩ := hmemF Q₁ hQ₁
        obtain ⟨hQ₂𝒮, -, hQ₂b⟩ := hmemF Q₂ hQ₂
        apply card_line_collinear_le hm hc (x₁ := x₁) (z₁ := z₁) hae (Ne.symm hne₂) F
        intro Q hQ
        obtain ⟨hQ𝒮, -, hQb⟩ := hmemF Q hQ
        refine ⟨(h𝒮 Q hQ𝒮).2.2.2, (h𝒮 Q hQ𝒮).2.1, ?_⟩
        have hcong : ∀ Q' : ℤ × ℤ, ((Q'.1 : ZMod p), (Q'.2 : ZMod p)) = b →
            (p : ℤ) ∣ Q'.1 - Q₁.1 ∧ (p : ℤ) ∣ Q'.2 - Q₁.2 := by
          intro Q' hQ'
          have h := hQ'.trans hQ₁b.symm
          simp only [Prod.mk.injEq] at h
          exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h.1.symm,
            (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h.2.symm⟩
        have hzero : ∀ Q' ∈ 𝒮, ev2 Q'.1 Q'.2 (lineQ d c x₁ z₁ a e) = 0 := by
          intro Q' hQ'
          rw [ev2_lineQ, (h𝒮 Q' hQ').2.2.2, sub_self]
        have hr : ¬ (p : ℤ) ∣ ev2 Q₁.1 Q₁.2 (Polynomial.derivative (lineQ d c x₁ z₁ a e)) := by
          rw [lineQ, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
            Polynomial.derivative_C, sub_zero, map_mul, map_pow, ev2_X]
          have hC : ev2 Q₁.1 Q₁.2 (Polynomial.C ((d : ℕ) : Polynomial ℤ)) = d := by
            simp
          rw [hC]
          intro hdvd
          rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdvd with h1 | h1
          · have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp h1)
            omega
          · exact hQ₁p ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h1)
        obtain ⟨hpx2, hpy2⟩ := hcong Q₂ hQ₂b
        obtain ⟨hpx3, hpy3⟩ := hcong Q hQb
        apply collinear_of_lt hp _ (hzero Q₁ hQ₁𝒮) (hzero Q₂ hQ₂𝒮) (hzero Q hQ𝒮) hpx2 hpy2
          hpx3 hpy3 hr
        obtain ⟨ht1, hy1, hyB1, -⟩ := h𝒮 Q₁ hQ₁𝒮
        obtain ⟨ht2, hy2, hyB2, -⟩ := h𝒮 Q₂ hQ₂𝒮
        obtain ⟨ht3, hy3, hyB3, -⟩ := h𝒮 Q hQ𝒮
        rw [abs_le] at ht1 ht2 ht3
        have ha : |(Q₂.1 - Q₁.1) * (Q.2 - Q₁.2)| ≤ 2 * T * B := by
          rw [abs_mul]
          exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
        have hb : |(Q.1 - Q₁.1) * (Q₂.2 - Q₁.2)| ≤ 2 * T * B := by
          rw [abs_mul]
          exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
            (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
        calc |(Q₂.1 - Q₁.1) * (Q.2 - Q₁.2) - (Q.1 - Q₁.1) * (Q₂.2 - Q₁.2)|
            ≤ |(Q₂.1 - Q₁.1) * (Q.2 - Q₁.2)| + |(Q.1 - Q₁.1) * (Q₂.2 - Q₁.2)| := abs_sub _ _
          _ ≤ 2 * T * B + 2 * T * B := add_le_add ha hb
          _ = 4 * (T : ℤ) * B := by ring
          _ < (p : ℤ) ^ 3 := hpTB
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have h1 := Nat.mul_le_mul_left d hZ
  linarith

/-! ### Degrees of determinants over `ℤ[x][z]` -/

/- Every coefficient (in the outer variable) has degree at most `b` in the inner variable. -/
private def XDegLe (f : Polynomial (Polynomial ℤ)) (b : ℕ) : Prop := ∀ j, (f.coeff j).natDegree ≤ b

private theorem XDegLe.mono {f : Polynomial (Polynomial ℤ)} {b b' : ℕ} (h : XDegLe f b)
    (hb : b ≤ b') :
    XDegLe f b' := fun j => (h j).trans hb

private theorem XDegLe.mul {f g : Polynomial (Polynomial ℤ)} {b₁ b₂ : ℕ} (hf : XDegLe f b₁)
    (hg : XDegLe g b₂) : XDegLe (f * g) (b₁ + b₂) := by
  intro j
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro x _
  exact Polynomial.natDegree_mul_le.trans (add_le_add (hf _) (hg _))

private theorem XDegLe.sum {ι : Type*} (s : Finset ι) {f : ι → Polynomial (Polynomial ℤ)} {b : ℕ}
    (h : ∀ i ∈ s, XDegLe (f i) b) : XDegLe (∑ i ∈ s, f i) b := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi j

private theorem XDegLe.one : XDegLe 1 0 := by
  intro j
  rw [Polynomial.coeff_one]
  split_ifs <;> simp

private theorem XDegLe.prod {ι : Type*} (s : Finset ι) {f : ι → Polynomial (Polynomial ℤ)} {b : ℕ}
    (h : ∀ i ∈ s, XDegLe (f i) b) : XDegLe (∏ i ∈ s, f i) (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using XDegLe.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact this.mono (by ring_nf; omega)

private theorem XDegLe.units_smul {f : Polynomial (Polynomial ℤ)} {b : ℕ} (h : XDegLe f b)
    (u : ℤˣ) :
    XDegLe (u • f) b := by
  intro j
  rcases Int.units_eq_one_or u with h1 | h1
  · rw [h1, one_smul]
    exact h j
  · rw [h1, Units.neg_smul, one_smul, Polynomial.coeff_neg, Polynomial.natDegree_neg]
    exact h j

private theorem natDegree_det_le {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℤ)))
    {b : ℕ} (h : ∀ i j, (M i j).natDegree ≤ b) : M.det.natDegree ≤ n * b := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => h _ _
    _ = n * b := by simp

private theorem xDegLe_det {n : ℕ} (M : Matrix (Fin n) (Fin n) (Polynomial (Polynomial ℤ))) {b : ℕ}
    (h : ∀ i j, XDegLe (M i j) b) : XDegLe M.det (n * b) := by
  rw [Matrix.det_apply]
  apply XDegLe.sum
  intro σ _
  have := XDegLe.prod Finset.univ (f := fun i => M (σ i) i) (b := b) fun i _ => h _ _
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.units_smul _

/- **Degrees of a resultant.** If every coefficient of `F` and of `G` has degree at most `b` in
`z` and at most `b` in `x`, the resultant `Res_{m,n}(F, G)` has degree at most `(m + n) b` in
each variable. -/
private theorem degrees_resultant_le (F G : Polynomial (Polynomial (Polynomial ℤ))) (m n b : ℕ)
    (hFz : ∀ j, (F.coeff j).natDegree ≤ b) (hGz : ∀ j, (G.coeff j).natDegree ≤ b)
    (hFx : ∀ j, XDegLe (F.coeff j) b) (hGx : ∀ j, XDegLe (G.coeff j) b) :
    (Polynomial.resultant F G m n).natDegree ≤ (m + n) * b ∧
      XDegLe (Polynomial.resultant F G m n) ((m + n) * b) := by
  have hz : ∀ i j, ((Polynomial.sylvester F G m n) i j).natDegree ≤ b := by
    intro i j
    rcases sylvester_entry F G m n i j with ⟨k, hk⟩ | ⟨k, hk⟩ | hk
    · rw [hk]; exact hFz k
    · rw [hk]; exact hGz k
    · rw [hk, Polynomial.natDegree_zero]; exact Nat.zero_le _
  have hx : ∀ i j, XDegLe ((Polynomial.sylvester F G m n) i j) b := by
    intro i j
    rcases sylvester_entry F G m n i j with ⟨k, hk⟩ | ⟨k, hk⟩ | hk
    · rw [hk]; exact hFx k
    · rw [hk]; exact hGx k
    · rw [hk]
      intro l
      rw [Polynomial.coeff_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  exact ⟨natDegree_det_le _ hz, xDegLe_det _ hx⟩

/-! ### The cube of monomials and the auxiliary polynomial -/

/- Identification of `Fin (K * (K * K))` with the cube `Fin K × Fin K × Fin K`. -/
private def cubeEquiv (K : ℕ) : Fin (K * (K * K)) ≃ Fin K × Fin K × Fin K :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

/- The exponents `(i, j, l)` of the `m`-th monomial `x ^ i y ^ j z ^ l` of the cube. -/
private def cubeMono (K : ℕ) (m : Fin (K * (K * K))) : ℕ × ℕ × ℕ :=
  ((cubeEquiv K m).1, (cubeEquiv K m).2.1, (cubeEquiv K m).2.2)

private theorem cubeMono_injective (K : ℕ) : Function.Injective (cubeMono K) := by
  intro a b h
  apply (cubeEquiv K).injective
  simp only [cubeMono, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))

private theorem cubeMono_lt (K : ℕ) (m : Fin (K * (K * K))) :
    (cubeMono K m).1 < K ∧ (cubeMono K m).2.1 < K ∧ (cubeMono K m).2.2 < K :=
  ⟨(cubeEquiv K m).1.isLt, (cubeEquiv K m).2.1.isLt, (cubeEquiv K m).2.2.isLt⟩

private theorem sum_cubeMono_deg (K : ℕ) :
    2 * ∑ m, ((cubeMono K m).1 + (cubeMono K m).2.1 + (cubeMono K m).2.2) =
      3 * (K * K) * (K * (K - 1)) := by
  have h1 : ∑ m, ((cubeMono K m).1 + (cubeMono K m).2.1 + (cubeMono K m).2.2) =
      ∑ q : Fin K × Fin K × Fin K, ((q.1 : ℕ) + q.2.1 + q.2.2) :=
    Equiv.sum_comp (cubeEquiv K) (fun q : Fin K × Fin K × Fin K => (q.1 : ℕ) + q.2.1 + q.2.2)
  set S0 := ∑ a : Fin K, (a : ℕ)
  have hs : S0 = ∑ a ∈ Finset.range K, a := Fin.sum_univ_eq_sum_range id K
  have hg : 2 * S0 = K * (K - 1) := by
    rw [hs, mul_comm, Finset.sum_range_id_mul_two]
  have S1 : ∑ q : Fin K × Fin K × Fin K, (q.1 : ℕ) = K * K * S0 := by
    calc ∑ q : Fin K × Fin K × Fin K, (q.1 : ℕ) = ∑ a : Fin K, ∑ _p : Fin K × Fin K, (a : ℕ) :=
          Fintype.sum_prod_type _
      _ = ∑ a : Fin K, K * K * (a : ℕ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            smul_eq_mul]
      _ = K * K * S0 := (Finset.mul_sum _ _ _).symm
  have S2 : ∑ q : Fin K × Fin K × Fin K, (q.2.1 : ℕ) = K * K * S0 := by
    calc ∑ q : Fin K × Fin K × Fin K, (q.2.1 : ℕ) =
          ∑ _a : Fin K, ∑ p : Fin K × Fin K, (p.1 : ℕ) := Fintype.sum_prod_type _
      _ = ∑ _a : Fin K, K * S0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [Finset.mul_sum]
      _ = K * K * S0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have S3 : ∑ q : Fin K × Fin K × Fin K, (q.2.2 : ℕ) = K * K * S0 := by
    calc ∑ q : Fin K × Fin K × Fin K, (q.2.2 : ℕ) =
          ∑ _a : Fin K, ∑ p : Fin K × Fin K, (p.2 : ℕ) := Fintype.sum_prod_type _
      _ = ∑ _a : Fin K, K * S0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rfl
      _ = K * K * S0 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, S1, S2, S3]
  have : 2 * (K * K * S0 + K * K * S0 + K * K * S0) = 3 * (K * K) * (2 * S0) := by ring
  rw [this, hg]

/- The auxiliary polynomial `∑ g m x ^ i y ^ j z ^ l`, as a polynomial in `y` over `ℤ[x][z]`. -/
private noncomputable def auxPoly {s : ℕ} (mono : Fin s → ℕ × ℕ × ℕ) (g : Fin s → ℤ) :
    Polynomial (Polynomial (Polynomial ℤ)) :=
  ∑ m, Polynomial.monomial (mono m).2.1
    (Polynomial.monomial (mono m).2.2 (Polynomial.monomial (mono m).1 (g m)))

private theorem eval_auxPoly {s : ℕ} (mono : Fin s → ℕ × ℕ × ℕ) (g : Fin s → ℤ) (x y z : ℤ) :
    ((auxPoly mono g).map (ev2 x z)).eval y = ∑ m, g m * monoVal (mono m) (x, y, z) := by
  rw [auxPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.map_monomial, Polynomial.eval_monomial, ev2_apply, Polynomial.map_monomial,
    Polynomial.eval_monomial, Polynomial.coe_evalRingHom, Polynomial.eval_monomial, monoVal]
  ring

private theorem coeff_monomial_apply {A : Type*} [Semiring A] (n j : ℕ) (r : A) :
    (Polynomial.monomial n r).coeff j = if n = j then r else 0 := by
  rw [Polynomial.coeff_monomial, Finsupp.single_apply]

private theorem coeff_auxPoly {s : ℕ} (mono : Fin s → ℕ × ℕ × ℕ) (g : Fin s → ℤ) (j : ℕ) :
    (auxPoly mono g).coeff j = ∑ m, if (mono m).2.1 = j then
      Polynomial.monomial (mono m).2.2 (Polynomial.monomial (mono m).1 (g m)) else 0 := by
  rw [auxPoly, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun m _ => coeff_monomial_apply _ _ _

private theorem coeff_coeff_monomial (l i l₀ i₀ : ℕ) (a : ℤ) :
    ((Polynomial.monomial l (Polynomial.monomial i a)).coeff l₀).coeff i₀ =
      if l = l₀ ∧ i = i₀ then a else 0 := by
  rw [coeff_monomial_apply]
  by_cases h1 : l = l₀ <;> by_cases h2 : i = i₀ <;> simp [h1, h2]

private theorem auxPoly_ne_zero {s : ℕ} {mono : Fin s → ℕ × ℕ × ℕ} (hinj : Function.Injective mono)
    {g : Fin s → ℤ} (hg : g ≠ 0) : auxPoly mono g ≠ 0 := by
  classical
  intro h0
  apply hg
  funext m₀
  have h := congrArg (fun G => (((G.coeff (mono m₀).2.1).coeff (mono m₀).2.2).coeff
    (mono m₀).1)) h0
  simp only [coeff_auxPoly, Polynomial.coeff_zero] at h
  rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at h
  rw [Finset.sum_eq_single m₀] at h
  · simpa [coeff_coeff_monomial] using h
  · intro m _ hm
    by_cases h1 : (mono m).2.1 = (mono m₀).2.1
    · simp only [h1, ↓reduceIte, coeff_coeff_monomial]
      by_cases h2 : (mono m).2.2 = (mono m₀).2.2 ∧ (mono m).1 = (mono m₀).1
      · exact absurd (hinj (Prod.ext h2.2 (Prod.ext h1 h2.1))) hm
      · simp only [h2, ↓reduceIte]
    · simp only [h1, ↓reduceIte, Polynomial.coeff_zero]
  · simp

/-! ### The resultant of the surface and an auxiliary polynomial -/

private theorem coeff_surfF (d : ℕ) (hd : 1 ≤ d) (c : ℤ) (j : ℕ) :
    (surfF d c).coeff j = if j = d then 1 else if j = 0 then -surfA d c else 0 := by
  rw [surfF, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  by_cases h1 : j = d
  · have h0 : j ≠ 0 := by omega
    simp [h1, show d ≠ 0 by omega]
  · by_cases h0 : j = 0
    · have hd0 : (0 : ℕ) ≠ d := by omega
      simp [h0, hd0]
    · simp [h1, h0]

private theorem natDegree_surfA_le (d : ℕ) (c : ℤ) : (surfA d c).natDegree ≤ d := by
  rw [surfA]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d) ?_)
  rw [Polynomial.natDegree_C]
  exact Nat.zero_le _

private theorem xDegLe_surfA (d : ℕ) (c : ℤ) : XDegLe (surfA d c) d := by
  intro j
  rw [surfA, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp
  · split_ifs
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le d) (by simp))
    · simp

private theorem l1_shiftHom_surfA_le (d : ℕ) (c x₀ z₀ : ℤ) {B : ℕ} (hx : |x₀| ≤ B) (hz : |z₀| ≤ B) :
    l1 (shiftHom x₀ z₀ (surfA d c)) ≤ (2 + |c|) * ((B : ℤ) + 1) ^ d := by
  have h : shiftHom x₀ z₀ (surfA d c) =
      (Polynomial.X + Polynomial.C z₀) ^ d + Polynomial.C (x₀ ^ d - c) := by
    rw [shiftHom_apply, surfA, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.add_comp, Polynomial.X_pow_comp,
      Polynomial.C_comp]
  rw [h]
  have hB1 : (1 : ℤ) ≤ (B : ℤ) + 1 := by linarith [Int.natCast_nonneg B]
  have hp1 : (1 : ℤ) ≤ ((B : ℤ) + 1) ^ d := one_le_pow₀ hB1
  have h1 : l1 ((Polynomial.X + Polynomial.C z₀) ^ d) ≤ ((B : ℤ) + 1) ^ d := by
    refine (l1_pow_le _ _).trans (pow_le_pow_left₀ (l1_nonneg _) ?_ d)
    have := l1_X_add_C_le z₀
    linarith
  have h2 : l1 (Polynomial.C (x₀ ^ d - c)) ≤ ((B : ℤ) + 1) ^ d + |c| * ((B : ℤ) + 1) ^ d := by
    rw [l1_C]
    have h3 : |x₀ ^ d| ≤ ((B : ℤ) + 1) ^ d := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) d
    have h4 : |c| ≤ |c| * ((B : ℤ) + 1) ^ d := le_mul_of_one_le_right (abs_nonneg _) hp1
    calc |x₀ ^ d - c| ≤ |x₀ ^ d| + |c| := abs_sub _ _
      _ ≤ _ := add_le_add h3 h4
  calc l1 ((Polynomial.X + Polynomial.C z₀) ^ d + Polynomial.C (x₀ ^ d - c))
      ≤ l1 ((Polynomial.X + Polynomial.C z₀) ^ d) + l1 (Polynomial.C (x₀ ^ d - c)) :=
        l1_add_le _ _
    _ ≤ ((B : ℤ) + 1) ^ d + (((B : ℤ) + 1) ^ d + |c| * ((B : ℤ) + 1) ^ d) := add_le_add h1 h2
    _ = (2 + |c|) * ((B : ℤ) + 1) ^ d := by ring

private theorem natDegree_auxPoly_le {K : ℕ} (g : Fin (K * (K * K)) → ℤ) :
    (auxPoly (cubeMono K) g).natDegree ≤ K - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m _
  refine (Polynomial.natDegree_monomial_le _).trans ?_
  have := (cubeMono_lt K m).2.1
  omega

private theorem coeff_auxPoly_bounds {K : ℕ} (g : Fin (K * (K * K)) → ℤ) (j : ℕ) :
    ((auxPoly (cubeMono K) g).coeff j).natDegree ≤ K - 1 ∧
      XDegLe ((auxPoly (cubeMono K) g).coeff j) (K - 1) := by
  rw [coeff_auxPoly]
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro m _
    split_ifs
    · refine (Polynomial.natDegree_monomial_le _).trans ?_
      have := (cubeMono_lt K m).2.2
      omega
    · simp
  · apply XDegLe.sum
    intro m _ l
    split_ifs
    · rw [coeff_monomial_apply]
      split_ifs
      · refine (Polynomial.natDegree_monomial_le _).trans ?_
        have := (cubeMono_lt K m).1
        omega
      · simp
    · simp

private theorem l1_shiftHom_coeff_auxPoly_le {K : ℕ} (g : Fin (K * (K * K)) → ℤ) (j : ℕ) {x₀ z₀ : ℤ}
    {B : ℕ} (hx : |x₀| ≤ B) (hz : |z₀| ≤ B) :
    l1 (shiftHom x₀ z₀ ((auxPoly (cubeMono K) g).coeff j)) ≤
      (∑ m, |g m|) * ((B : ℤ) + 1) ^ (2 * K) := by
  rw [coeff_auxPoly, map_sum]
  refine (l1_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  have hB1 : (1 : ℤ) ≤ (B : ℤ) + 1 := by linarith [Int.natCast_nonneg B]
  split_ifs
  · refine (l1_shiftHom_monomial_le x₀ z₀ (g m) _ _ hx hz).trans ?_
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 ?_) (abs_nonneg _)
    have := cubeMono_lt K m
    omega
  · rw [map_zero, l1_zero]
    exact mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)

/- **Vanishing of the resultant.** If `(x, y, z)` lies on the surface and the auxiliary polynomial
vanishes there, the resultant vanishes at `(x, z)`. -/
private theorem ev2_resultant_eq_zero {d : ℕ} (hd : 1 ≤ d) {c : ℤ} {s : ℕ}
    (mono : Fin s → ℕ × ℕ × ℕ)
    (g : Fin s → ℤ) {x y z : ℤ} (hS : y ^ d = x ^ d + z ^ d - c)
    (hG : ∑ m, g m * monoVal (mono m) (x, y, z) = 0) :
    ev2 x z (Polynomial.resultant (surfF d c) (auxPoly mono g)) = 0 := by
  have hFdeg : (surfF d c).natDegree = d := by rw [surfF, Polynomial.natDegree_X_pow_sub_C]
  obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant (surfF d c)
    (auxPoly mono g) le_rfl le_rfl (Or.inl (by omega))
  have h := congrArg (fun P => (P.map (ev2 x z)).eval y) hpq
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C] at h
  have hF : ((surfF d c).map (ev2 x z)).eval y = 0 := by
    rw [surfF, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ev2_surfA]
    linarith
  rw [hF, eval_auxPoly, hG, zero_mul, zero_mul, zero_add] at h
  exact h.symm

private theorem exists_eval_ne_zero_Icc {f : Polynomial ℤ} (hf : f ≠ 0) {B : ℕ}
    (h : f.natDegree < 2 * B + 1) : ∃ x : ℤ, |x| ≤ B ∧ f.eval x ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.Icc (-(B : ℤ)) B).val ⊆ f.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_Icc] at hx
    exact (Polynomial.mem_roots hf).mpr (hcon x (abs_le.mpr hx))
  have hcard := Polynomial.card_le_degree_of_subset_roots hsub
  rw [Int.card_Icc] at hcard
  omega

/- A nonzero `R` of small degrees does not vanish at some point of the box. -/
private theorem exists_ne_zero_in_box {R : Polynomial (Polynomial ℤ)} (hR : R ≠ 0) {δx δz B : ℕ}
    (hdz : R.natDegree ≤ δz) (hdx : XDegLe R δx) (hB : δx + δz ≤ 2 * B) :
    ∃ x₀ z₀ : ℤ, |x₀| ≤ B ∧ |z₀| ≤ B ∧ ev2 x₀ z₀ R ≠ 0 := by
  have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
  obtain ⟨x₀, hx₀, hlx⟩ := exists_eval_ne_zero_Icc hlc (B := B)
    (by have := hdx R.natDegree; rw [Polynomial.leadingCoeff]; omega)
  have hRx : R.map (Polynomial.evalRingHom x₀) ≠ 0 := by
    intro h0
    apply hlx
    have h1 : (R.map (Polynomial.evalRingHom x₀)).coeff R.natDegree = 0 := by
      rw [h0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h1
    exact h1
  obtain ⟨z₀, hz₀, hRz⟩ := exists_eval_ne_zero_Icc hRx (B := B)
    (by have := (Polynomial.natDegree_map_le (f := Polynomial.evalRingHom x₀) (p := R)); omega)
  exact ⟨x₀, z₀, hx₀, hz₀, by rwa [ev2_apply]⟩

/-! ### The surface points of a residue class -/

/- The integer points of a line of rational slope `λ` through an integer point `(x₁, z₁)` are
`(x₁ + t λ.den, z₁ + t λ.num)`. -/
private theorem rat_line_param {lam μ : ℚ} {x₁ z₁ x z : ℤ} (h₁ : (z₁ : ℚ) = lam * x₁ + μ)
    (h : (z : ℚ) = lam * x + μ) :
    ∃ t : ℤ, x = x₁ + t * lam.den ∧ z = z₁ + t * lam.num := by
  have hden : (lam.den : ℚ) ≠ 0 := by exact_mod_cast lam.den_nz
  have hlam : lam * lam.den = lam.num := by
    have := Rat.num_div_den lam
    field_simp at this ⊢
    linarith
  have hq : ((lam.den : ℤ) * (z - z₁) : ℚ) = (lam.num * (x - x₁) : ℚ) := by
    have : ((z : ℚ) - z₁) = lam * ((x : ℚ) - x₁) := by rw [h, h₁]; ring
    push_cast
    rw [this, ← hlam]
    ring
  have hz : (lam.den : ℤ) * (z - z₁) = lam.num * (x - x₁) := by exact_mod_cast hq
  have hcop : IsCoprime (lam.den : ℤ) lam.num := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [Int.gcd, Int.natAbs_natCast] using lam.reduced
  have hdvd : (lam.den : ℤ) ∣ x - x₁ := hcop.dvd_of_dvd_mul_left ⟨z - z₁, by linarith⟩
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, by linarith, ?_⟩
  have hden' : (lam.den : ℤ) ≠ 0 := by exact_mod_cast lam.den_nz
  have : (lam.den : ℤ) * (z - z₁) = (lam.den : ℤ) * (t * lam.num) := by rw [hz, ht]; ring
  have := mul_left_cancel₀ hden' this
  linarith

/- **The surface points with a given resultant.** Let `d = 4 m`, let `c` not be a `d`-th power,
and let `R ≠ 0` have degrees at most `δz` in `z` and `δx` in `x`. Let `Pts` be a finite set of
points `(x, y, z)` of `y ^ d = x ^ d + z ^ d - c` with `|x|, |z| ≤ B`, `0 < y ≤ B` and
`R(x, z) = 0`. Given `P₀` and a prime `p'` as in `card_generic_zeros_le` and
`card_over_line_le`, the number of points is at most
`8 P₀ δz (δx + δz) ^ 2 + (δx + δz) (d (2 d p') + d ⌊B / p'⌋)`. -/
private theorem card_class_points_le {m : ℕ} (hm : 0 < m) {c : ℤ}
    (hc : ∀ n : ℕ, (n : ℤ) ^ (4 * m) ≠ c) {R : Polynomial (Polynomial ℤ)} (hR : R ≠ 0)
    {δx δz : ℕ} (hdz : R.natDegree ≤ δz) (hdx : XDegLe R δx) {B P₀ : ℕ}
    (hP₀δ : δz < P₀) (hP₀B : 8 * (B : ℤ) ^ 2 < (P₀ : ℤ) ^ 3) {L : ℝ}
    (hL : ∀ x z : ℤ, |x| ≤ B → |z| ≤ B → ∀ k,
      Real.log |(ev2 x z (Polynomial.hasseDeriv k R) : ℝ)| ≤ L)
    (hΘ : 3 * L < ∑ p ∈ (Finset.Ioc P₀ (4 * P₀)).filter Nat.Prime, Real.log p)
    {p' : ℕ} (hp' : p'.Prime) (hp'd : 4 * m < p')
    (hp'B : 4 * (2 * B : ℕ) * (B : ℤ) < (p' : ℤ) ^ 3) (hB : δx + δz ≤ 2 * B)
    (Pts : Finset (ℤ × ℤ × ℤ))
    (hPts : ∀ P ∈ Pts, |P.1| ≤ B ∧ 0 < P.2.1 ∧ P.2.1 ≤ B ∧ |P.2.2| ≤ B ∧
      P.2.1 ^ (4 * m) = P.1 ^ (4 * m) + P.2.2 ^ (4 * m) - c ∧ ev2 P.1 P.2.2 R = 0) :
    (Pts.card : ℝ) ≤ 8 * P₀ * δz * (δx + δz) ^ 2 +
      (δx + δz) * ((4 * m * (p' * (4 * m + 4 * m)) + 4 * m * (B / p') : ℕ) : ℝ) := by
  classical
  set d := 4 * m with hd
  set lineB : ℕ := 4 * m * (p' * (4 * m + 4 * m)) + 4 * m * (B / p')
  have hd0 : d ≠ 0 := by omega
  -- the projection is injective
  set proj : ℤ × ℤ × ℤ → ℤ × ℤ := fun P => (P.1, P.2.2)
  have hproj : Set.InjOn proj (Pts : Set (ℤ × ℤ × ℤ)) := by
    intro P hP Q hQ h
    simp only [proj, Prod.mk.injEq] at h
    obtain ⟨-, hP0, -, -, hPe, -⟩ := hPts P hP
    obtain ⟨-, hQ0, -, -, hQe, -⟩ := hPts Q hQ
    have : P.2.1 ^ d = Q.2.1 ^ d := by rw [hPe, hQe, h.1, h.2]
    have hy := (pow_left_inj₀ hP0.le hQ0.le hd0).mp this
    exact Prod.ext h.1 (Prod.ext hy h.2)
  -- the line bound for any set of points over a line
  have hline : ∀ (x₁ z₁ a e : ℤ), (a ≠ 0 ∨ e ≠ 0) → ∀ 𝒬 ⊆ Pts,
      (∀ P ∈ 𝒬, ∃ t : ℤ, |t| ≤ (2 * B : ℕ) ∧ P.1 = x₁ + t * a ∧ P.2.2 = z₁ + t * e) →
      𝒬.card ≤ lineB := by
    intro x₁ z₁ a e hae 𝒬 h𝒬 ht
    choose! tf htf using ht
    set f : ℤ × ℤ × ℤ → ℤ × ℤ := fun P => (tf P, P.2.1)
    have hfinj : Set.InjOn f (𝒬 : Set (ℤ × ℤ × ℤ)) := by
      intro P hP Q hQ h
      simp only [f, Prod.mk.injEq] at h
      obtain ⟨-, hP1, hP2⟩ := htf P hP
      obtain ⟨-, hQ1, hQ2⟩ := htf Q hQ
      exact Prod.ext (by rw [hP1, hQ1, h.1]) (Prod.ext h.2 (by rw [hP2, hQ2, h.1]))
    rw [← Finset.card_image_of_injOn hfinj]
    apply card_over_line_le hm hc (x₁ := x₁) (z₁ := z₁) hae hp' hp'd hp'B
    intro Q hQ
    rw [Finset.mem_image] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    obtain ⟨-, hy0, hyB, -, hPe, -⟩ := hPts P (h𝒬 hP)
    obtain ⟨htB, hP1, hP2⟩ := htf P hP
    refine ⟨htB, hy0, hyB, ?_⟩
    simp only [f]
    rw [hPe, hP1, hP2]
  -- generic and non-generic points
  set Pg := Pts.filter fun P => Generic R (proj P)
  set Pn := Pts.filter fun P => ¬ Generic R (proj P)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Pts) (fun P => Generic R (proj P))
  -- generic points
  have hgen : ((Pg.image proj).card : ℝ) ≤ 8 * P₀ * δz * (δx + δz) ^ 2 := by
    obtain ⟨x₀, z₀, hx₀, hz₀, hR₀⟩ := exists_ne_zero_in_box hR hdz hdx hB
    have hL₀ : Real.log |(ev2 x₀ z₀ R : ℝ)| ≤ L := by
      have := hL x₀ z₀ hx₀ hz₀ 0
      rwa [Polynomial.hasseDeriv_zero'] at this
    apply card_generic_zeros_le hdz hdx hP₀δ hP₀B (Pg.image proj) _ _ (x₀, z₀) hR₀ hL₀ hΘ
    · intro Q hQ
      rw [Finset.mem_image] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      obtain ⟨hPPts, hPg⟩ := Finset.mem_filter.mp hP
      obtain ⟨hx, -, -, hz, -, hR0⟩ := hPts P hPPts
      exact ⟨hx, hz, hR0, hPg⟩
    · intro Q hQ
      rw [Finset.mem_image] at hQ
      obtain ⟨P, hP, rfl⟩ := hQ
      obtain ⟨hx, -, -, hz, -, -⟩ := hPts P (Finset.mem_filter.mp hP).1
      exact hL _ _ hx hz _
  have hgen' : Pg.card = (Pg.image proj).card :=
    (Finset.card_image_of_injOn (hproj.mono fun P hP =>
      (Finset.mem_filter.mp (Finset.mem_coe.mp hP)).1)).symm
  -- non-generic points lie over few lines
  set V := R.leadingCoeff.roots.toFinset
  set W := ((toQ R).roots.toFinset).filter fun ρ => ρ.natDegree ≤ 1
  have hlc : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
  have hQ0 : toQ R ≠ 0 := by
    rw [toQ, Ne, Polynomial.map_eq_zero_iff (Polynomial.map_injective _
      (RingHom.injective_int (Int.castRingHom ℚ)))]
    exact hR
  have hV : V.card ≤ δx :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hdx R.natDegree))
  have hW : W.card ≤ δz :=
    (Finset.card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans hdz)))
  have hcover : Pn ⊆ V.biUnion (fun x₁ => Pts.filter fun P => P.1 = x₁) ∪
      W.biUnion (fun ρ => Pts.filter fun P => ρ.eval (P.1 : ℚ) = P.2.2) := by
    intro P hP
    obtain ⟨hPPts, hng⟩ := Finset.mem_filter.mp hP
    simp only [Generic, proj, not_and_or, not_not, not_forall] at hng
    rw [Finset.mem_union]
    rcases hng with hv | ⟨ρ, hρ1, hρ2, hρ3⟩
    · left
      rw [Finset.mem_biUnion]
      refine ⟨P.1, ?_, Finset.mem_filter.mpr ⟨hPPts, rfl⟩⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hlc, Polynomial.IsRoot.def]
      have h1 : (R.map (Polynomial.evalRingHom P.1)).coeff R.natDegree = 0 := by
        rw [hv, Polynomial.coeff_zero]
      rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom] at h1
      exact h1
    · right
      rw [Finset.mem_biUnion]
      refine ⟨ρ, Finset.mem_filter.mpr ⟨?_, hρ1⟩, Finset.mem_filter.mpr ⟨hPPts, hρ2⟩⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ0, Polynomial.IsRoot.def]
      exact hρ3
  have hvert : ∀ x₁ ∈ V, (Pts.filter fun P => P.1 = x₁).card ≤ lineB := by
    intro x₁ _
    apply hline x₁ 0 0 1 (Or.inr one_ne_zero) _ (Finset.filter_subset _ _)
    intro P hP
    obtain ⟨hPPts, hPx⟩ := Finset.mem_filter.mp hP
    obtain ⟨-, -, -, hz, -, -⟩ := hPts P hPPts
    refine ⟨P.2.2, ?_, by rw [hPx]; ring, by ring⟩
    push_cast
    linarith
  have hrat : ∀ ρ ∈ W, (Pts.filter fun P => ρ.eval (P.1 : ℚ) = P.2.2).card ≤ lineB := by
    intro ρ hρ
    have hρ1 := (Finset.mem_filter.mp hρ).2
    by_cases hne : (Pts.filter fun P => ρ.eval (P.1 : ℚ) = P.2.2).Nonempty
    · obtain ⟨P₁, hP₁⟩ := hne
      obtain ⟨hP₁Pts, hP₁ρ⟩ := Finset.mem_filter.mp hP₁
      have hρform := Polynomial.eq_X_add_C_of_natDegree_le_one hρ1
      have hev : ∀ x : ℚ, ρ.eval x = ρ.coeff 1 * x + ρ.coeff 0 := by
        intro x
        conv_lhs => rw [hρform]
        simp
      have hden : (0 : ℤ) < ((ρ.coeff 1).den : ℤ) := by exact_mod_cast (ρ.coeff 1).den_pos
      apply hline P₁.1 P₁.2.2 ((ρ.coeff 1).den) ((ρ.coeff 1).num) (Or.inl hden.ne') _
        (Finset.filter_subset _ _)
      intro P hP
      obtain ⟨hPPts, hPρ⟩ := Finset.mem_filter.mp hP
      obtain ⟨t, ht1, ht2⟩ := rat_line_param (lam := ρ.coeff 1) (μ := ρ.coeff 0)
        (x₁ := P₁.1) (z₁ := P₁.2.2) (x := P.1) (z := P.2.2)
        ((hev _).symm.trans hP₁ρ).symm ((hev _).symm.trans hPρ).symm
      refine ⟨t, ?_, ht1, ht2⟩
      obtain ⟨hx, -, -, -, -, -⟩ := hPts P hPPts
      obtain ⟨hx₁, -, -, -, -, -⟩ := hPts P₁ hP₁Pts
      have h1 : |t * ((ρ.coeff 1).den : ℤ)| ≤ 2 * B := by
        have : t * ((ρ.coeff 1).den : ℤ) = P.1 - P₁.1 := by linarith
        rw [this]
        rw [abs_le] at hx hx₁ ⊢
        constructor <;> linarith
      have h2 : |t| ≤ |t * ((ρ.coeff 1).den : ℤ)| := by
        rw [abs_mul, abs_of_pos hden]
        exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      push_cast
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hng : Pn.card ≤ (δx + δz) * lineB := by
    calc Pn.card ≤ (V.biUnion (fun x₁ => Pts.filter fun P => P.1 = x₁) ∪
          W.biUnion (fun ρ => Pts.filter fun P => ρ.eval (P.1 : ℚ) = P.2.2)).card :=
          Finset.card_le_card hcover
      _ ≤ (V.biUnion (fun x₁ => Pts.filter fun P => P.1 = x₁)).card +
          (W.biUnion (fun ρ => Pts.filter fun P => ρ.eval (P.1 : ℚ) = P.2.2)).card :=
          Finset.card_union_le _ _
      _ ≤ (∑ x₁ ∈ V, (Pts.filter fun P => P.1 = x₁).card) +
          ∑ ρ ∈ W, (Pts.filter fun P => ρ.eval (P.1 : ℚ) = P.2.2).card :=
          add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ V.card * lineB + W.card * lineB := by
          refine add_le_add ?_ ?_
          · calc _ ≤ ∑ _x ∈ V, lineB := Finset.sum_le_sum hvert
              _ = V.card * lineB := by rw [Finset.sum_const, smul_eq_mul]
          · calc _ ≤ ∑ _x ∈ W, lineB := Finset.sum_le_sum hrat
              _ = W.card * lineB := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ δx * lineB + δz * lineB := add_le_add (Nat.mul_le_mul_right _ hV)
          (Nat.mul_le_mul_right _ hW)
      _ = (δx + δz) * lineB := by ring
  have htot : Pts.card = Pg.card + Pn.card := hsplit.symm
  have hng' : (Pn.card : ℝ) ≤ (δx + δz) * (lineB : ℝ) := by exact_mod_cast hng
  rw [htot]
  push_cast
  rw [hgen']
  linarith

/-! ### The count of surface points in a box -/

/- The bound for the coefficients after specialization used in the count. -/
private noncomputable def bvalR (c : ℤ) (m K B : ℕ) : ℝ :=
  (2 + |(c : ℝ)|) * ((B : ℝ) + 1) ^ (4 * m) +
    (K * (K * K) : ℕ) * (((K * (K * K) : ℕ) : ℝ) * (B : ℝ) ^ (3 * (K - 1))) ^ (K * (K * K)) *
      ((B : ℝ) + 1) ^ (2 * K)

/- The logarithmic size bound for the Hasse derivative values used in the count. -/
private noncomputable def LvalR (c : ℤ) (m K B : ℕ) : ℝ :=
  Real.log (((4 * m + (K - 1)).factorial : ℝ) * bvalR c m K B ^ (4 * m + (K - 1)))

private theorem log_abs_le_log_of_abs_le {v M : ℤ} (hM : 1 ≤ M) (h : |v| ≤ M) {N : ℝ}
    (hN : (M : ℝ) ≤ N) : Real.log |(v : ℝ)| ≤ Real.log N := by
  by_cases hv : v = 0
  · rw [hv, Int.cast_zero, abs_zero, Real.log_zero]
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  · apply Real.log_le_log
    · rw [abs_pos]
      exact_mod_cast hv
    · rw [← Int.cast_abs]
      exact (by exact_mod_cast h : ((|v| : ℤ) : ℝ) ≤ M).trans hN

/- **The count of surface points in a box.** Let `c` not be a `256`-th power, let `K ≤ 256`, let
`p ≠ 2` be a prime not dividing `c` with `p ^ e > s! B ^ D` for the cube of `s = K ^ 3` monomials
of total degree `D`, and let `P₀` and `p'` satisfy the conditions of the plane count. Then the
points of `y ^ 256 = x ^ 256 + z ^ 256 - c` with `|x|, |z| ≤ B` and `0 < y ≤ B` number at most
`p ^ 3 (8 P₀ δ (2 δ) ^ 2 + 2 δ (256 (512 p') + 256 ⌊B / p'⌋))`, where `δ = (255 + K) 256`. -/
private theorem card_surface_box_le {n m : ℕ} (hn : 1 ≤ n) (hm : 0 < m) (hnm : 2 ^ n = 4 * m)
    {c : ℤ} (hc : ∀ k : ℕ, (k : ℤ) ^ (4 * m) ≠ c) {K : ℕ}
    (hK1 : 1 ≤ K) (hK : K ≤ 4 * m) {B : ℕ} (hB1 : 1 ≤ B) {p : ℕ} (hp : p.Prime)
    (hpc : ¬ (p : ℤ) ∣ c) (hp2 : p ≠ 2) {τ e : ℕ}
    (he : 6 * (e : ℤ) ≤ 6 * τ * (K * (K * K) : ℕ) - (τ * (τ + 1) * (τ + 2) : ℕ))
    (hbig : ((K * (K * K)).factorial : ℝ) * (B : ℝ) ^
      (∑ m, ((cubeMono K m).1 + (cubeMono K m).2.1 + (cubeMono K m).2.2)) < (p : ℝ) ^ e)
    {P₀ : ℕ} (hP₀δ : (4 * m + (K - 1)) * (4 * m) < P₀)
    (hP₀B : 8 * (B : ℤ) ^ 2 < (P₀ : ℤ) ^ 3)
    (hΘ : 3 * LvalR c m K B < ∑ q ∈ (Finset.Ioc P₀ (4 * P₀)).filter Nat.Prime, Real.log q)
    {p' : ℕ} (hp' : p'.Prime) (hp'd : 4 * m < p')
    (hp'B : 4 * (2 * B : ℕ) * (B : ℤ) < (p' : ℤ) ^ 3)
    (hBδ : (4 * m + (K - 1)) * (4 * m) + (4 * m + (K - 1)) * (4 * m) ≤ 2 * B) :
    ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (-(B : ℤ)) B).filter
      fun P : ℤ × ℤ × ℤ => P.2.1 ^ (4 * m) = P.1 ^ (4 * m) + P.2.2 ^ (4 * m) - c).card ≤
      (8 * P₀ * ((4 * m + (K - 1)) * (4 * m)) *
        ((4 * m + (K - 1)) * (4 * m) + (4 * m + (K - 1)) * (4 * m)) ^ 2 +
        ((4 * m + (K - 1)) * (4 * m) + (4 * m + (K - 1)) * (4 * m)) *
          (4 * m * (p' * (4 * m + 4 * m)) + 4 * m * (B / p'))) * (p * (p * p)) := by
  classical
  have : Fact p.Prime := Fact.mk hp
  set d := 4 * m with hd
  set δ := (d + (K - 1)) * d with hδ
  set s := K * (K * K) with hs
  set lineB := 4 * m * (p' * (4 * m + 4 * m)) + 4 * m * (B / p')
  set nfib := 8 * P₀ * δ * (δ + δ) ^ 2 + (δ + δ) * lineB
  set 𝒜 := (Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (-(B : ℤ)) B).filter
      fun P : ℤ × ℤ × ℤ => P.2.1 ^ d = P.1 ^ d + P.2.2 ^ d - c
  have hmem : ∀ P ∈ 𝒜, |P.1| ≤ B ∧ 1 ≤ P.2.1 ∧ P.2.1 ≤ B ∧ |P.2.2| ≤ B ∧
      P.2.1 ^ d = P.1 ^ d + P.2.2 ^ d - c := by
    intro P hP
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_Icc, Finset.mem_Icc] at hP
    obtain ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, heq⟩ := hP
    exact ⟨abs_le.mpr ⟨hx1, hx2⟩, hy1, hy2, abs_le.mpr ⟨hz1, hz2⟩, heq⟩
  have hpd : ¬ (p : ℤ) ∣ (d : ℕ) := by
    intro h
    have h1 : p ∣ 2 ^ n := by
      have : p ∣ d := Int.natCast_dvd_natCast.mp h
      rwa [hnm]
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1))
  set κ : ℤ × ℤ × ℤ → ZMod p × ZMod p × ZMod p :=
    fun P => ((P.1 : ZMod p), (P.2.1 : ZMod p), (P.2.2 : ZMod p))
  have hfib : ∀ b ∈ (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)),
      (𝒜.filter fun P => κ P = b).card ≤ nfib := by
    intro b _
    set 𝒞 := 𝒜.filter fun P => κ P = b
    by_cases hne : 𝒞.Nonempty
    · obtain ⟨P₀', hP₀'⟩ := hne
      obtain ⟨hP₀'𝒜, hκ₀⟩ := Finset.mem_filter.mp hP₀'
      obtain ⟨-, -, -, -, hS₀⟩ := hmem P₀' hP₀'𝒜
      have hcong : ∀ P ∈ 𝒞, (p : ℤ) ∣ P.1 - P₀'.1 ∧ (p : ℤ) ∣ P.2.1 - P₀'.2.1 ∧
          (p : ℤ) ∣ P.2.2 - P₀'.2.2 := by
        intro P hP
        have h := (Finset.mem_filter.mp hP).2.trans hκ₀.symm
        simp only [κ, Prod.mk.injEq] at h
        exact ⟨(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h.1.symm,
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h.2.1.symm,
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp h.2.2.symm⟩
      have hbox : ∀ P ∈ 𝒞, |P.1| ≤ B ∧ |P.2.1| ≤ B ∧ |P.2.2| ≤ B := by
        intro P hP
        obtain ⟨hx, hy1, hy2, hz, -⟩ := hmem P (Finset.mem_filter.mp hP).1
        exact ⟨hx, abs_le.mpr ⟨by linarith, hy2⟩, hz⟩
      have hdet : ∀ P : Fin s → ℤ × ℤ × ℤ, Function.Injective P → (∀ i, P i ∈ 𝒞) →
          (Matrix.of fun i m => monoVal (cubeMono K m) (P i)).det = 0 := by
        intro P _ hP
        exact det_class_eq_zero hp hpd hpc hB1 (cubeMono K) P₀' P hS₀
          (fun i => (hmem (P i) (Finset.mem_filter.mp (hP i)).1).2.2.2.2)
          (fun i => (hcong (P i) (hP i)).1) (fun i => (hcong (P i) (hP i)).2.1)
          (fun i => (hcong (P i) (hP i)).2.2) (fun i => hbox (P i) (hP i)) he hbig
      have hs0 : 0 < s := by positivity
      obtain ⟨g, hg0, hgH, hgvan⟩ := exists_aux_coeffs hs0 hB1 (cubeMono K)
        (k := 3 * (K - 1)) (fun m => by have := cubeMono_lt K m; omega) 𝒞 hbox hdet
      set G := auxPoly (cubeMono K) g
      set R := Polynomial.resultant (surfF d c) G
      have hG0 : G ≠ 0 := auxPoly_ne_zero (cubeMono_injective K) hg0
      have hGdeg : G.natDegree ≤ K - 1 := natDegree_auxPoly_le g
      have hFdeg : (surfF d c).natDegree = d := by
        rw [surfF, Polynomial.natDegree_X_pow_sub_C]
      have hR0 : R ≠ 0 := by
        have hc' : ∀ k : ℕ, (k : ℤ) ^ (2 ^ n) ≠ c := by rw [hnm]; exact hc
        have := resultant_surfF_ne_zero hn hc' hG0 (by rw [hnm]; omega)
        rwa [hnm] at this
      -- degrees of `R`
      have hFz : ∀ j, ((surfF d c).coeff j).natDegree ≤ d := by
        intro j
        rw [coeff_surfF d (by omega) c j]
        split_ifs
        · simp
        · rw [Polynomial.natDegree_neg]; exact natDegree_surfA_le d c
        · simp
      have hFx : ∀ j, XDegLe ((surfF d c).coeff j) d := by
        intro j l
        rw [coeff_surfF d (by omega) c j]
        split_ifs
        · rw [Polynomial.coeff_one]; split_ifs <;> simp
        · rw [Polynomial.coeff_neg, Polynomial.natDegree_neg]; exact xDegLe_surfA d c l
        · simp
      have hGz : ∀ j, (G.coeff j).natDegree ≤ d := fun j =>
        ((coeff_auxPoly_bounds g j).1).trans (by omega)
      have hGx : ∀ j, XDegLe (G.coeff j) d := fun j =>
        ((coeff_auxPoly_bounds g j).2).mono (by omega)
      obtain ⟨hRz, hRx⟩ := degrees_resultant_le (surfF d c) G (surfF d c).natDegree
        G.natDegree d hFz hGz hFx hGx
      have hδ' : ((surfF d c).natDegree + G.natDegree) * d ≤ δ := by
        rw [hFdeg]
        exact Nat.mul_le_mul_right _ (by omega)
      have hRz' : R.natDegree ≤ δ := hRz.trans hδ'
      have hRx' : XDegLe R δ := hRx.mono hδ'
      -- values of Hasse derivatives of `R`
      have hL : ∀ x z : ℤ, |x| ≤ B → |z| ≤ B → ∀ k,
          Real.log |(ev2 x z (Polynomial.hasseDeriv k R) : ℝ)| ≤ LvalR c m K B := by
        intro x z hx hz k
        set bint : ℤ := (2 + |c|) * ((B : ℤ) + 1) ^ d + (∑ m', |g m'|) * ((B : ℤ) + 1) ^ (2 * K)
        have hB0 : (1 : ℤ) ≤ (B : ℤ) + 1 := by linarith [Int.natCast_nonneg B]
        have hbint1 : 1 ≤ bint := by
          have h1 : (1 : ℤ) ≤ ((B : ℤ) + 1) ^ d := one_le_pow₀ hB0
          have h2 : (0 : ℤ) ≤ (∑ m, |g m|) * ((B : ℤ) + 1) ^ (2 * K) :=
            mul_nonneg (Finset.sum_nonneg fun m _ => abs_nonneg _) (by positivity)
          have h3 : (2 : ℤ) ≤ 2 + |c| := by linarith [abs_nonneg c]
          nlinarith
        have hFb : ∀ j, l1 (shiftHom x z ((surfF d c).coeff j)) ≤ bint := by
          intro j
          have h2 : (0 : ℤ) ≤ (∑ m, |g m|) * ((B : ℤ) + 1) ^ (2 * K) :=
            mul_nonneg (Finset.sum_nonneg fun m _ => abs_nonneg _) (by positivity)
          rw [coeff_surfF d (by omega) c j]
          split_ifs
          · rw [map_one, l1_one]; exact hbint1
          · rw [map_neg, l1_neg]
            have := l1_shiftHom_surfA_le d c x z hx hz
            linarith
          · rw [map_zero, l1_zero]; linarith
        have hGb : ∀ j, l1 (shiftHom x z (G.coeff j)) ≤ bint := by
          intro j
          have := l1_shiftHom_coeff_auxPoly_le g j hx hz
          have h1 : (0 : ℤ) ≤ (2 + |c|) * ((B : ℤ) + 1) ^ d :=
            mul_nonneg (by positivity) (by positivity)
          linarith
        have hval := abs_ev2_hasseDeriv_resultant_le (surfF d c) G (surfF d c).natDegree
          G.natDegree k x z (by linarith) hFb hGb
        have hmono : (((surfF d c).natDegree + G.natDegree).factorial : ℤ) *
            bint ^ ((surfF d c).natDegree + G.natDegree) ≤
            ((d + (K - 1)).factorial : ℤ) * bint ^ (d + (K - 1)) := by
          rw [hFdeg]
          apply mul_le_mul
          · exact_mod_cast Nat.factorial_le (by omega)
          · exact pow_le_pow_right₀ hbint1 (by omega)
          · positivity
          · positivity
        have hbR : (bint : ℝ) ≤ bvalR c m K B := by
          set H : ℝ := ((s : ℝ) * (B : ℝ) ^ (3 * (K - 1))) ^ s with hH
          have hsum : ((∑ m', |g m'| : ℤ) : ℝ) ≤ (s : ℝ) * H := by
            rw [Int.cast_sum]
            calc ∑ m', ((|g m'| : ℤ) : ℝ) ≤ ∑ _m' : Fin s, H :=
                  Finset.sum_le_sum fun m' _ => hgH m'
              _ = (s : ℝ) * H := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcast : (bint : ℝ) = (2 + |(c : ℝ)|) * ((B : ℝ) + 1) ^ d +
              ((∑ m', |g m'| : ℤ) : ℝ) * ((B : ℝ) + 1) ^ (2 * K) := by
            simp only [bint]
            push_cast
            ring
          have hb : bvalR c m K B = (2 + |(c : ℝ)|) * ((B : ℝ) + 1) ^ d +
              (s : ℝ) * H * ((B : ℝ) + 1) ^ (2 * K) := by
            simp only [bvalR, hH, hs, hd]
          rw [hcast, hb]
          have hpow : (0 : ℝ) ≤ ((B : ℝ) + 1) ^ (2 * K) := by positivity
          have := mul_le_mul_of_nonneg_right hsum hpow
          linarith
        have hM1 : (1 : ℤ) ≤ ((d + (K - 1)).factorial : ℤ) * bint ^ (d + (K - 1)) := by
          have h1 : (1 : ℤ) ≤ ((d + (K - 1)).factorial : ℤ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
          have h2 : (1 : ℤ) ≤ bint ^ (d + (K - 1)) := one_le_pow₀ hbint1
          exact one_le_mul_of_one_le_of_one_le h1 h2
        have hvalM : |ev2 x z (Polynomial.hasseDeriv k R)| ≤
            ((d + (K - 1)).factorial : ℤ) * bint ^ (d + (K - 1)) := hval.trans hmono
        have hN : ((((d + (K - 1)).factorial : ℤ) * bint ^ (d + (K - 1)) : ℤ) : ℝ) ≤
            ((d + (K - 1)).factorial : ℝ) * bvalR c m K B ^ (d + (K - 1)) := by
          rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by exact_mod_cast zero_le_one.trans hbint1) hbR _
        have hfin := log_abs_le_log_of_abs_le hM1 hvalM hN
        rw [LvalR]
        exact hfin
      have hcount := card_class_points_le hm hc hR0 hRz' hRx' hP₀δ hP₀B hL
        hΘ hp' hp'd hp'B hBδ 𝒞 (fun P hP => by
          obtain ⟨hx, hy1, hy2, hz, heq⟩ := hmem P (Finset.mem_filter.mp hP).1
          refine ⟨hx, by linarith, hy2, hz, heq, ?_⟩
          apply ev2_resultant_eq_zero (by omega) (cubeMono K) g heq
          exact hgvan P hP)
      have : (𝒞.card : ℝ) ≤ (nfib : ℝ) := by
        refine hcount.trans (le_of_eq ?_)
        simp only [nfib, lineB]
        push_cast
        ring
      exact_mod_cast this
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      exact Nat.zero_le _
  have hmaps : ∀ P ∈ 𝒜, κ P ∈ (Finset.univ : Finset (ZMod p × ZMod p × ZMod p)) :=
    fun P _ => Finset.mem_univ _
  have := Finset.card_le_mul_card_image_of_maps_to hmaps nfib hfib
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card] at this
  exact this

/-! ### Many primes in `(x, 4 x]` -/

private theorem sum_log_primes_Ioc (x : ℕ) :
    ∑ p ∈ (Finset.Ioc x (4 * x)).filter Nat.Prime, Real.log p =
      Chebyshev.theta ((4 * x : ℕ) : ℝ) - Chebyshev.theta (x : ℝ) := by
  classical
  simp only [Chebyshev.theta, Nat.floor_natCast]
  have hu : Finset.Ioc 0 (4 * x) = Finset.Ioc 0 x ∪ Finset.Ioc x (4 * x) :=
    (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le x) (by omega)).symm
  have hd : Disjoint (Finset.Ioc 0 x) (Finset.Ioc x (4 * x)) :=
    Finset.Ioc_disjoint_Ioc_of_le le_rfl
  rw [hu, Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd)]
  ring

/- **Many primes in `(x, 4 x]`.** For all large `x`, the primes in `(x, 4 x]` have
`∑ log p ≥ x`. -/
private theorem eventually_le_sum_log_primes :
    ∀ᶠ x : ℕ in Filter.atTop,
      (x : ℝ) ≤ ∑ p ∈ (Finset.Ioc x (4 * x)).filter Nat.Prime, Real.log p := by
  have hE : (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) + Real.log (x + 2)) =o[Filter.atTop]
      id := by
    refine Chebyshev.isLittleO_psi_sub_theta_id.add ?_
    have h1 : (fun x : ℝ => x + 2) =O[Filter.atTop] id := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
      simp only [id, Real.norm_eq_abs]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    exact (Real.isLittleO_log_id_atTop.comp_tendsto
      (Filter.tendsto_atTop_add_const_right _ 2 Filter.tendsto_id)).trans_isBigO h1
  have h4 : Filter.Tendsto (fun x : ℝ => 4 * x) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop (by norm_num)
  have hE4 : (fun x : ℝ => (Chebyshev.psi (4 * x) - Chebyshev.theta (4 * x)) +
      Real.log (4 * x + 2)) =o[Filter.atTop] id := by
    have h := hE.comp_tendsto h4
    refine h.trans_isBigO ?_
    refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp, id, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx]
  have hlog2 := Real.log_two_gt_d9
  have hε : (0 : ℝ) < (2 * Real.log 2 - 1) / 2 := by linarith
  have hev := hE4.def hε
  have hevN := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hev
  filter_upwards [hevN, Filter.eventually_ge_atTop 4] with x hx hx4
  rw [sum_log_primes_Ioc]
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hx4' : (4 : ℝ) ≤ x := by exact_mod_cast hx4
  have hψ := Chebyshev.psi_ge' (x := 4 * (x : ℝ)) (by positivity)
  have hθ := Chebyshev.theta_le_log4_mul_x hx0
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  simp only [id, Real.norm_eq_abs] at hx
  have habs := le_abs_self ((Chebyshev.psi (4 * (x : ℝ)) - Chebyshev.theta (4 * (x : ℝ))) +
    Real.log (4 * (x : ℝ) + 2))
  rw [abs_of_nonneg hx0] at hx
  push_cast
  nlinarith

/-! ### Asymptotics of the parameters -/

private theorem LvalR_le (c : ℤ) (m K : ℕ) : ∃ A A' : ℝ, ∀ B : ℕ, 1 ≤ B →
    LvalR c m K B ≤ A + A' * Real.log B := by
  set s := K * (K * K)
  set k := 3 * (K - 1)
  set M := 4 * m + (K - 1)
  set E₀ := 4 * m + k * s + 2 * K
  set C₀ : ℝ := (2 + |(c : ℝ)|) * 2 ^ (4 * m) + (s : ℝ) * (s : ℝ) ^ s * 2 ^ (2 * K)
  refine ⟨Real.log (M.factorial : ℝ) + M * Real.log C₀, M * E₀, fun B hB => ?_⟩
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have hc0 : (0 : ℝ) ≤ |(c : ℝ)| := abs_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hT1 : (2 + |(c : ℝ)|) * ((B : ℝ) + 1) ^ (4 * m) ≤
      (2 + |(c : ℝ)|) * 2 ^ (4 * m) * (B : ℝ) ^ E₀ := by
    have h1 : ((B : ℝ) + 1) ^ (4 * m) ≤ (2 * (B : ℝ)) ^ (4 * m) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 : (B : ℝ) ^ (4 * m) ≤ (B : ℝ) ^ E₀ := pow_le_pow_right₀ hB1 (by omega)
    rw [mul_pow] at h1
    calc (2 + |(c : ℝ)|) * ((B : ℝ) + 1) ^ (4 * m)
        ≤ (2 + |(c : ℝ)|) * (2 ^ (4 * m) * (B : ℝ) ^ (4 * m)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ (2 + |(c : ℝ)|) * (2 ^ (4 * m) * (B : ℝ) ^ E₀) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by positivity))
            (by linarith)
      _ = _ := by ring
  have hT2 : (s : ℝ) * ((s : ℝ) * (B : ℝ) ^ k) ^ s * ((B : ℝ) + 1) ^ (2 * K) ≤
      (s : ℝ) * (s : ℝ) ^ s * 2 ^ (2 * K) * (B : ℝ) ^ E₀ := by
    have h1 : ((B : ℝ) + 1) ^ (2 * K) ≤ (2 * (B : ℝ)) ^ (2 * K) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have h2 : (B : ℝ) ^ (k * s + 2 * K) ≤ (B : ℝ) ^ E₀ := pow_le_pow_right₀ hB1 (by omega)
    rw [mul_pow] at h1
    calc (s : ℝ) * ((s : ℝ) * (B : ℝ) ^ k) ^ s * ((B : ℝ) + 1) ^ (2 * K)
        ≤ (s : ℝ) * ((s : ℝ) * (B : ℝ) ^ k) ^ s * (2 ^ (2 * K) * (B : ℝ) ^ (2 * K)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (s : ℝ) * (s : ℝ) ^ s * 2 ^ (2 * K) * (B : ℝ) ^ (k * s + 2 * K) := by
          rw [mul_pow, ← pow_mul, pow_add]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hb : bvalR c m K B ≤ C₀ * (B : ℝ) ^ E₀ := by
    simp only [bvalR]
    calc _ ≤ (2 + |(c : ℝ)|) * 2 ^ (4 * m) * (B : ℝ) ^ E₀ +
          (s : ℝ) * (s : ℝ) ^ s * 2 ^ (2 * K) * (B : ℝ) ^ E₀ := add_le_add hT1 hT2
      _ = C₀ * (B : ℝ) ^ E₀ := by simp only [C₀]; ring
  have hbpos : 0 < bvalR c m K B := by
    simp only [bvalR]
    have h1 : 0 < (2 + |(c : ℝ)|) * ((B : ℝ) + 1) ^ (4 * m) := by positivity
    have h2 : 0 ≤ (s : ℝ) * ((s : ℝ) * (B : ℝ) ^ k) ^ s * ((B : ℝ) + 1) ^ (2 * K) := by
      positivity
    linarith
  have hC₀ : 0 < C₀ := by
    simp only [C₀]
    have h1 : 0 < (2 + |(c : ℝ)|) * 2 ^ (4 * m) := by positivity
    have h2 : 0 ≤ (s : ℝ) * (s : ℝ) ^ s * 2 ^ (2 * K) := by positivity
    linarith
  have hF : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  have hBE : (0 : ℝ) < (B : ℝ) ^ E₀ := by positivity
  calc LvalR c m K B = Real.log ((M.factorial : ℝ) * bvalR c m K B ^ M) := rfl
    _ ≤ Real.log ((M.factorial : ℝ) * (C₀ * (B : ℝ) ^ E₀) ^ M) := by
        apply Real.log_le_log (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbpos.le hb M) hF.le
    _ = Real.log (M.factorial : ℝ) + M * Real.log C₀ + (M : ℝ) * (E₀ : ℝ) * Real.log B := by
        rw [Real.log_mul hF.ne' (by positivity), Real.log_pow,
          Real.log_mul hC₀.ne' hBE.ne', Real.log_pow]
        ring

/- **The size condition on the plane prime eventually holds.** -/
private theorem eventually_Theta_gt (c : ℤ) (m K δ : ℕ) :
    ∀ᶠ B : ℕ in Filter.atTop, 3 * LvalR c m K B <
      ∑ q ∈ (Finset.Ioc (⌈2 * (B : ℝ) ^ ((2 : ℝ) / 3)⌉₊ + δ + 1)
        (4 * (⌈2 * (B : ℝ) ^ ((2 : ℝ) / 3)⌉₊ + δ + 1))).filter Nat.Prime, Real.log q := by
  obtain ⟨A, A', hA⟩ := LvalR_le c m K
  have h23 : (0 : ℝ) < 2 / 3 := by norm_num
  have hlog : (fun x : ℝ => A + A' * Real.log x) =o[Filter.atTop]
      (fun x : ℝ => x ^ ((2 : ℝ) / 3)) := by
    refine Asymptotics.IsLittleO.add ?_ ((isLittleO_log_rpow_atTop h23).const_mul_left A')
    rw [Asymptotics.isLittleO_const_left]
    exact Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop h23))
  have hev1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (hlog.def (by norm_num : (0 : ℝ) < 1 / 2))
  set P₀ : ℕ → ℕ := fun B => ⌈2 * (B : ℝ) ^ ((2 : ℝ) / 3)⌉₊ + δ + 1
  have hP₀ : Filter.Tendsto P₀ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    have h := (tendsto_rpow_atTop h23).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h.eventually (Filter.eventually_ge_atTop (M : ℝ))] with B hB
    simp only [Function.comp] at hB
    have h1 : (M : ℝ) ≤ ⌈2 * (B : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by
      have := Nat.le_ceil (2 * (B : ℝ) ^ ((2 : ℝ) / 3))
      have h0 : (0 : ℝ) ≤ (B : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      linarith
    have h2 : M ≤ ⌈2 * (B : ℝ) ^ ((2 : ℝ) / 3)⌉₊ := by exact_mod_cast h1
    simp only [P₀]
    omega
  have hev2 := hP₀.eventually eventually_le_sum_log_primes
  filter_upwards [hev1, hev2, Filter.eventually_ge_atTop 1] with B h1 h2 hB
  simp only [Real.norm_eq_abs] at h1
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : (0 : ℝ) < (B : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  rw [abs_of_pos hb0] at h1
  have hL := hA B hB
  have hle := le_abs_self (A + A' * Real.log B)
  have hc := Nat.le_ceil (2 * (B : ℝ) ^ ((2 : ℝ) / 3))
  have hP : ((⌈2 * (B : ℝ) ^ ((2 : ℝ) / 3)⌉₊ : ℕ) : ℝ) < (P₀ B : ℝ) := by
    simp only [P₀]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) δ]
  simp only [P₀] at h2 hP ⊢
  linarith

/- A prime above `|c| + 2` whose `e`-th power exceeds `X`, of size `O(|c| + X ^ (1 / e))`. -/
private theorem exists_prime_pow_gt (c : ℤ) {X : ℝ} (hX : 0 ≤ X) {e : ℕ} (he : e ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ c.natAbs + 2 < p ∧ X < (p : ℝ) ^ e ∧
      (p : ℝ) ≤ 2 * ((c.natAbs : ℝ) + 5 + X ^ ((e : ℝ)⁻¹)) := by
  set Y := X ^ ((e : ℝ)⁻¹)
  have hY : 0 ≤ Y := by positivity
  set Q := max (c.natAbs + 3) (⌈Y⌉₊ + 1)
  obtain ⟨p, hp, hQp, hpQ⟩ := Nat.exists_prime_lt_and_le_two_mul Q (by positivity)
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · have : c.natAbs + 3 ≤ Q := le_max_left _ _
    omega
  · have h1 : Y < p := by
      have h2 : ⌈Y⌉₊ + 1 ≤ Q := le_max_right _ _
      have h3 : (⌈Y⌉₊ : ℝ) + 1 ≤ Q := by exact_mod_cast h2
      have h4 : (Q : ℝ) < p := by exact_mod_cast hQp
      have h5 := Nat.le_ceil Y
      linarith
    have h6 : Y ^ e = X := Real.rpow_inv_natCast_pow hX he
    rw [← h6]
    exact pow_lt_pow_left₀ h1 hY he
  · have hQ : (Q : ℝ) ≤ (c.natAbs : ℝ) + 3 + (⌈Y⌉₊ + 1) := by
      have : Q ≤ c.natAbs + 3 + (⌈Y⌉₊ + 1) := max_le (by omega) (by omega)
      exact_mod_cast this
    have hc := Nat.ceil_lt_add_one hY
    have hp2 : (p : ℝ) ≤ 2 * Q := by exact_mod_cast hpQ
    linarith

/- A prime above `n₀` and above `b`, of size at most `2 (b + n₀ + 2)`. -/
private theorem exists_prime_gt_real {b : ℝ} (hb : 0 ≤ b) (n₀ : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n₀ < p ∧ b < p ∧ (p : ℝ) ≤ 2 * (b + n₀ + 2) := by
  set Q := ⌈b⌉₊ + n₀ + 1
  obtain ⟨p, hp, hQp, hpQ⟩ := Nat.exists_prime_lt_and_le_two_mul Q (by positivity)
  refine ⟨p, hp, by omega, ?_, ?_⟩
  · have h4 : (Q : ℝ) < p := by exact_mod_cast hQp
    have h5 := Nat.le_ceil b
    have : (Q : ℝ) = ⌈b⌉₊ + n₀ + 1 := by simp [Q]
    linarith [Nat.cast_nonneg (α := ℝ) n₀]
  · have hc := Nat.ceil_lt_add_one hb
    have hp2 : (p : ℝ) ≤ 2 * Q := by exact_mod_cast hpQ
    have : (Q : ℝ) = ⌈b⌉₊ + n₀ + 1 := by simp [Q]
    linarith

/- **The count of surface points in a box, asymptotically.** For `c` not a `256`-th power there is
`C` with at most `C B ^ (2 / 3 + 3 D / e)` points of `y ^ 256 = x ^ 256 + z ^ 256 - c` with
`|x|, |z| ≤ B` and `0 < y ≤ B`, for all large `B`, where `D = 6417285120` and
`e = 64772567328`. -/
private theorem eventually_card_surface_le {c : ℤ} (hc : ∀ k : ℕ, (k : ℤ) ^ (4 * 64) ≠ c) :
    ∃ C : ℝ, ∀ᶠ B : ℕ in Filter.atTop,
      (((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (-(B : ℤ)) B).filter
        fun P : ℤ × ℤ × ℤ => P.2.1 ^ (4 * 64) = P.1 ^ (4 * 64) + P.2.2 ^ (4 * 64) - c).card :
          ℝ) ≤ C * (B : ℝ) ^ ((2 : ℝ) / 3 + 3 * ((6417285120 : ℕ) : ℝ) / (64772567328 : ℕ)) := by
  classical
  -- opaque names for the numerical parameters, so that no tactic evaluates them
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 256 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, δ = (4 * 64 + (K - 1)) * (4 * 64) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = K * (K * K) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ,
      D = ∑ m, ((cubeMono K m).1 + (cubeMono K m).2.1 + (cubeMono K m).2.2) := ⟨_, rfl⟩
  have hD : D = 6417285120 := by
    have h := sum_cubeMono_deg K
    rw [← hDdef] at h
    have h2 : 3 * (K * K) * (K * (K - 1)) = 12834570240 := by rw [hK]
    omega
  obtain ⟨e, he_def⟩ : ∃ e : ℕ, e = 64772567328 := ⟨_, rfl⟩
  have he : 6 * (e : ℤ) ≤ 6 * (5792 : ℕ) * ((K * (K * K) : ℕ) : ℤ) -
      ((5792 * (5792 + 1) * (5792 + 2) : ℕ) : ℤ) := by
    rw [he_def, hK]
    norm_num
  obtain ⟨Cp, hCp⟩ : ∃ Cp : ℝ,
      Cp = 2 * (((c.natAbs : ℕ) : ℝ) + 5 + ((s.factorial : ℕ) : ℝ) ^ ((e : ℝ)⁻¹)) := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = 8 * ((δ : ℝ) + 4) * δ * ((δ : ℝ) + δ) ^ 2 +
      ((δ : ℝ) + δ) * (4 * 64 * (520 * (4 * 64 + 4 * 64)) + 4 * 64) := ⟨_, rfl⟩
  refine ⟨C₁ * Cp ^ 3, ?_⟩
  filter_upwards [eventually_Theta_gt c 64 K δ, Filter.eventually_ge_atTop (δ + 1)] with B hΘ hBδ
  have hB1 : 1 ≤ B := le_trans (Nat.le_add_left 1 δ) hBδ
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hB0 : (0 : ℝ) < B := by linarith
  set b : ℝ := (B : ℝ) ^ ((2 : ℝ) / 3) with hb
  have hb1 : 1 ≤ b := Real.one_le_rpow hBr (by norm_num)
  have hb3 : b ^ 3 = (B : ℝ) ^ 2 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
    norm_num
  have hbB : (B : ℝ) ≤ b ^ 2 := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
    calc (B : ℝ) = (B : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (B : ℝ) ^ ((2 : ℝ) / 3 * ((2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hBr (by norm_num)
  -- the primes
  have hc0 : c ≠ 0 := by
    intro h
    exact hc 0 (by rw [h]; norm_num)
  have hX : (0 : ℝ) ≤ ((s.factorial : ℕ) : ℝ) * (B : ℝ) ^ D :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0.le _)
  obtain ⟨p, hp, hpc', hpX, hpbound⟩ := exists_prime_pow_gt c hX (e := e) (by rw [he_def]; norm_num)
  obtain ⟨p', hp', hp'n, hp'b, hp'bound⟩ := exists_prime_gt_real (b := 2 * b) (by positivity)
    (4 * 64)
  have hpc : ¬ (p : ℤ) ∣ c := by
    intro h
    have h1 : p ∣ c.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr h
      simpa using this
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hc0) h1
    exact absurd (lt_of_le_of_lt this (by linarith : c.natAbs < p)) (lt_irrefl _)
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hpc'
    exact absurd hpc' (by simp)
  set P₀ : ℕ := ⌈2 * b⌉₊ + δ + 1 with hP₀
  have hP₀δ : δ < P₀ := by
    simp only [hP₀]
    omega
  have hP₀r : 2 * b < (P₀ : ℝ) := by
    have := Nat.le_ceil (2 * b)
    simp only [hP₀]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) δ]
  have hcube : ∀ q : ℕ, 2 * b < (q : ℝ) → 8 * (B : ℝ) ^ 2 < (q : ℝ) ^ 3 := by
    intro q hq
    have h1 : (2 * b) ^ 3 < (q : ℝ) ^ 3 := pow_lt_pow_left₀ hq (by positivity) (by norm_num)
    rw [mul_pow, hb3] at h1
    linarith
  have hP₀B : 8 * (B : ℤ) ^ 2 < (P₀ : ℤ) ^ 3 := by
    have := hcube P₀ hP₀r
    exact_mod_cast this
  have hp'B : 4 * ((2 * B : ℕ) : ℤ) * (B : ℤ) < (p' : ℤ) ^ 3 := by
    have := hcube p' hp'b
    have h2 : (4 * ((2 * B : ℕ) : ℝ) * (B : ℝ)) = 8 * (B : ℝ) ^ 2 := by push_cast; ring
    have h3 : (4 * ((2 * B : ℕ) : ℝ) * (B : ℝ)) < (p' : ℝ) ^ 3 := by rw [h2]; exact this
    exact_mod_cast h3
  have hBδ' : δ + δ ≤ 2 * B := by
    have : δ ≤ B := le_trans (Nat.le_succ δ) hBδ
    linarith
  have hpX' : (((K * (K * K)).factorial : ℕ) : ℝ) * (B : ℝ) ^
      (∑ m, ((cubeMono K m).1 + (cubeMono K m).2.1 + (cubeMono K m).2.2)) < (p : ℝ) ^ e := by
    have h := hpX
    rw [hs, hDdef] at h
    exact h
  have hP₀δ' : (4 * 64 + (K - 1)) * (4 * 64) < P₀ := by rw [← hδ]; exact hP₀δ
  have hBδ'' : (4 * 64 + (K - 1)) * (4 * 64) + (4 * 64 + (K - 1)) * (4 * 64) ≤ 2 * B := by
    rw [← hδ]; exact hBδ'
  have hmain := card_surface_box_le (n := 8) (m := 64) (by norm_num) (by norm_num) (by norm_num)
    hc (K := K) (by rw [hK]; norm_num) (by rw [hK]) hB1 hp hpc hp2 (τ := 5792) he hpX'
    hP₀δ' hP₀B hΘ hp' hp'n hp'B hBδ''
  rw [← hδ] at hmain
  have hmainR : ((((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (1 : ℤ) B ×ˢ
      Finset.Icc (-(B : ℤ)) B).filter fun P : ℤ × ℤ × ℤ =>
        P.2.1 ^ (4 * 64) = P.1 ^ (4 * 64) + P.2.2 ^ (4 * 64) - c).card : ℕ) : ℝ) ≤
      (8 * (P₀ : ℝ) * δ * ((δ : ℝ) + δ) ^ 2 + ((δ : ℝ) + δ) *
        (256 * ((p' : ℝ) * 512) + 256 * ((B / p' : ℕ) : ℝ))) *
        ((p : ℝ) * ((p : ℝ) * (p : ℝ))) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hmain
    push_cast at h
    exact h
  -- the pieces
  have hδ0 : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hP₀le : (P₀ : ℝ) ≤ ((δ : ℝ) + 4) * b := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * b by positivity)
    have h2 : (P₀ : ℝ) = (⌈2 * b⌉₊ : ℝ) + δ + 1 := by simp only [hP₀]; push_cast; ring
    nlinarith
  have hp'le : (p' : ℝ) ≤ 520 * b := by
    have : ((4 * 64 : ℕ) : ℝ) = 256 := by norm_num
    rw [this] at hp'bound
    linarith
  have hBp' : ((B / p' : ℕ) : ℝ) ≤ b := by
    have h1 : ((B / p' : ℕ) : ℝ) ≤ (B : ℝ) / p' := Nat.cast_div_le
    have hb0 : (0 : ℝ) < b := by linarith
    have hp'0 : (0 : ℝ) < p' := by linarith
    have h2 : (B : ℝ) / p' ≤ (B : ℝ) / (2 * b) :=
      div_le_div_of_nonneg_left hB0.le (by positivity) hp'b.le
    have h3 : (B : ℝ) / (2 * b) ≤ b := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  set β : ℝ := (B : ℝ) ^ ((D : ℝ) / e) with hβ
  have hβ1 : 1 ≤ β := Real.one_le_rpow hBr (by positivity)
  have hple : (p : ℝ) ≤ Cp * β := by
    have hX' : (((s.factorial : ℕ) : ℝ) * (B : ℝ) ^ D) ^ ((e : ℝ)⁻¹) =
        ((s.factorial : ℕ) : ℝ) ^ ((e : ℝ)⁻¹) * β := by
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity), hβ, ← Real.rpow_natCast,
        ← Real.rpow_mul hB0.le]
      congr 2
    rw [hX'] at hpbound
    have hf : (0 : ℝ) ≤ ((s.factorial : ℕ) : ℝ) ^ ((e : ℝ)⁻¹) := by positivity
    have hc' : (0 : ℝ) ≤ ((c.natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : 2 * (((c.natAbs : ℕ) : ℝ) + 5) ≤ 2 * (((c.natAbs : ℕ) : ℝ) + 5) * β :=
      le_mul_of_one_le_right (by positivity) hβ1
    rw [hCp]
    linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hp'0 : (0 : ℝ) ≤ p' := Nat.cast_nonneg p'
  have hbound : (8 * (P₀ : ℝ) * δ * ((δ : ℝ) + δ) ^ 2 + ((δ : ℝ) + δ) *
        (256 * ((p' : ℝ) * 512) + 256 * ((B / p' : ℕ) : ℝ))) *
        ((p : ℝ) * ((p : ℝ) * (p : ℝ))) ≤
      (8 * (((δ : ℝ) + 4) * b) * δ * ((δ : ℝ) + δ) ^ 2 + ((δ : ℝ) + δ) *
        (256 * ((520 * b) * 512) + 256 * b)) *
        ((Cp * β) * ((Cp * β) * (Cp * β))) := by
    have hCpβ : 0 ≤ Cp * β := le_trans hp0 hple
    gcongr
  have hexp : b * β ^ 3 = (B : ℝ) ^ ((2 : ℝ) / 3 + 3 * ((6417285120 : ℕ) : ℝ) /
      (64772567328 : ℕ)) := by
    rw [hb, hβ, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le, ← Real.rpow_add hB0, hD, he_def]
    congr 1
    push_cast
    ring
  calc _ ≤ _ := hmainR
    _ ≤ _ := hbound
    _ = C₁ * Cp ^ 3 * (b * β ^ 3) := by rw [hC₁]; ring
    _ = _ := by rw [hexp]

/-! ### The shifted powers are sparse for `d = 256` -/

open Classical in
/- The indices `x < N` with a positive-base representation are at most `|c| + 1` plus the
surface points in a box containing all their solutions. -/
private theorem card_shifted_le_box {d : ℕ} {c : ℤ} (N B : ℕ)
    (hB : ∀ x y z : ℕ, x < N → c.natAbs < x → 0 < y → 0 < z →
      (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d → x ≤ B ∧ y ≤ B ∧ z ≤ B) :
    ((Finset.range N).filter fun x : ℕ =>
      ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d).card ≤
      c.natAbs + 1 + ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.Icc (1 : ℤ) B ×ˢ
        Finset.Icc (-(B : ℤ)) B).filter fun P : ℤ × ℤ × ℤ =>
          P.2.1 ^ d = P.1 ^ d + P.2.2 ^ d - c).card := by
  classical
  set S := (Finset.range N).filter fun x : ℕ =>
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (x : ℤ) ^ d - c = (y : ℤ) ^ d - (z : ℤ) ^ d
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ c.natAbs)
  have h1 : (S.filter fun x => x ≤ c.natAbs).card ≤ c.natAbs + 1 := by
    calc _ ≤ (Finset.range (c.natAbs + 1)).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [Finset.mem_range]
          omega
      _ = c.natAbs + 1 := Finset.card_range _
  have h2 : (S.filter fun x => ¬ x ≤ c.natAbs).card ≤ ((Finset.Icc (-(B : ℤ)) B ×ˢ
      Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (-(B : ℤ)) B).filter fun P : ℤ × ℤ × ℤ =>
        P.2.1 ^ d = P.1 ^ d + P.2.2 ^ d - c).card := by
    have hsol : ∀ x ∈ S.filter (fun x => ¬ x ≤ c.natAbs), ∃ yz : ℕ × ℕ, 0 < yz.1 ∧ 0 < yz.2 ∧
        (x : ℤ) ^ d - c = (yz.1 : ℤ) ^ d - (yz.2 : ℤ) ^ d := by
      intro x hx
      obtain ⟨y, z, hy, hz, h⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      exact ⟨(y, z), hy, hz, h⟩
    choose! yz hyz using hsol
    refine Finset.card_le_card_of_injOn (fun x => ((x : ℤ), ((yz x).1 : ℤ), ((yz x).2 : ℤ)))
      ?_ ?_
    · intro x hx
      have hx' := Finset.mem_coe.mp hx
      obtain ⟨hy, hz, h⟩ := hyz x hx'
      obtain ⟨hxS, hxc⟩ := Finset.mem_filter.mp hx'
      have hxN := Finset.mem_range.mp (Finset.mem_filter.mp hxS).1
      obtain ⟨hxB, hyB, hzB⟩ := hB x _ _ hxN (by omega) hy hz h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
        Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
      dsimp only
      refine ⟨⟨⟨by omega, by exact_mod_cast hxB⟩, ⟨by exact_mod_cast hy, by exact_mod_cast hyB⟩,
        ⟨by omega, by exact_mod_cast hzB⟩⟩, by linarith⟩
    · intro x _ x' _ h
      simp only [Prod.mk.injEq] at h
      exact_mod_cast h.1
  omega

/- **The shifted powers are sparse for `d = 256`.** -/
private theorem shiftedPowerSparsePos_256 : ShiftedPowerSparsePos (4 * 64) := by
  classical
  intro c hc Kc
  obtain ⟨C, hC⟩ := eventually_card_surface_le hc
  set η₀ : ℝ := (2 : ℝ) / 3 + 3 * ((6417285120 : ℕ) : ℝ) / (64772567328 : ℕ) with hη₀def
  set η₁ : ℝ := η₀ * (256 / 255) with hη₁def
  have hη₁ : η₁ < 1 := by
    rw [hη₁def, hη₀def]
    norm_num
  have hη₀ : 0 ≤ η₀ := by rw [hη₀def]; positivity
  set Cp : ℝ := max C 0
  -- the box size
  set Bf : ℕ → ℕ := fun N => ⌈(2 * (N : ℝ) ^ (4 * 64)) ^ ((255 : ℝ)⁻¹)⌉₊ with hBf
  have hBN : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ (2 * (N : ℝ) ^ (4 * 64)) ^ ((255 : ℝ)⁻¹) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : ((N : ℝ) ^ 255) ^ ((255 : ℝ)⁻¹) = N := by
      have := Real.pow_rpow_inv_natCast (x := (N : ℝ)) (by positivity) (n := 255) (by norm_num)
      simpa using this
    have : (N : ℝ) ^ 255 ≤ (N : ℝ) ^ (4 * 64) := pow_le_pow_right₀ hN1 (by norm_num)
    have h2 : (0 : ℝ) ≤ (N : ℝ) ^ (4 * 64) := by positivity
    calc (N : ℝ) = ((N : ℝ) ^ 255) ^ ((255 : ℝ)⁻¹) := h1.symm
      _ ≤ (2 * (N : ℝ) ^ (4 * 64)) ^ ((255 : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hBf_tend : Filter.Tendsto Bf Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have h := (hBN N hN).trans (Nat.le_ceil _)
    exact Nat.cast_le.mp h
  have hev := hBf_tend.eventually hC
  -- the box contains all solutions
  have hbox : ∀ N : ℕ, c.natAbs < N → ∀ x y z : ℕ, x < N → c.natAbs < x → 0 < y → 0 < z →
      (x : ℤ) ^ (4 * 64) - c = (y : ℤ) ^ (4 * 64) - (z : ℤ) ^ (4 * 64) →
        x ≤ Bf N ∧ y ≤ Bf N ∧ z ≤ Bf N := by
    intro N hN x y z hxN hxc hy hz h
    have hN1 : 1 ≤ N := by omega
    obtain ⟨hzy, hy255⟩ := lt_and_pow_le_of_solution (d := 4 * 64) (by norm_num) hc hxc h
    have hcN : (c.natAbs : ℤ) ≤ (N : ℤ) ^ (4 * 64) := by
      have h1 : (c.natAbs : ℤ) < N := by exact_mod_cast hN
      have h2 : (N : ℤ) ≤ (N : ℤ) ^ (4 * 64) :=
        le_self_pow₀ (by exact_mod_cast hN1) (by norm_num)
      linarith
    have hxpow : (x : ℤ) ^ (4 * 64) ≤ (N : ℤ) ^ (4 * 64) :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hxN.le) _
    have habs : -c ≤ (c.natAbs : ℤ) := by
      rw [← Int.abs_eq_natAbs]
      exact neg_le_abs c
    have hyZ : (y : ℤ) ^ 255 ≤ 2 * (N : ℤ) ^ (4 * 64) := by
      have : (4 * 64 - 1 : ℕ) = 255 := by norm_num
      rw [this] at hy255
      linarith
    have hyR : (y : ℝ) ^ 255 ≤ 2 * (N : ℝ) ^ (4 * 64) := by exact_mod_cast hyZ
    have hyle : (y : ℝ) ≤ (2 * (N : ℝ) ^ (4 * 64)) ^ ((255 : ℝ)⁻¹) := by
      have h1 : ((y : ℝ) ^ 255) ^ ((255 : ℝ)⁻¹) = y := by
        have := Real.pow_rpow_inv_natCast (x := (y : ℝ)) (by positivity) (n := 255) (by norm_num)
        simpa using this
      calc (y : ℝ) = ((y : ℝ) ^ 255) ^ ((255 : ℝ)⁻¹) := h1.symm
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hyR (by norm_num)
    have hyB : y ≤ Bf N := Nat.cast_le.mp (hyle.trans (Nat.le_ceil _))
    have hxB : x ≤ Bf N := by
      have h := (hBN N hN1).trans (Nat.le_ceil _)
      have : N ≤ Bf N := Nat.cast_le.mp h
      omega
    exact ⟨hxB, hyB, by omega⟩
  -- the size of the box
  have hBf_le : ∀ N : ℕ, 1 ≤ N → (Bf N : ℝ) ≤ 3 * (N : ℝ) ^ ((256 : ℝ) / 255) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : (2 * (N : ℝ) ^ (4 * 64)) ^ ((255 : ℝ)⁻¹) =
        (2 : ℝ) ^ ((255 : ℝ)⁻¹) * (N : ℝ) ^ ((256 : ℝ) / 255) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 2
    have h2 : (2 : ℝ) ^ ((255 : ℝ)⁻¹) ≤ 2 := by
      calc (2 : ℝ) ^ ((255 : ℝ)⁻¹) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ ((256 : ℝ) / 255) := Real.one_le_rpow hN1 (by norm_num)
    have h4 : (Bf N : ℝ) < (2 * (N : ℝ) ^ (4 * 64)) ^ ((255 : ℝ)⁻¹) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [h1] at h4
    have h5 : (2 : ℝ) ^ ((255 : ℝ)⁻¹) * (N : ℝ) ^ ((256 : ℝ) / 255) ≤
        2 * (N : ℝ) ^ ((256 : ℝ) / 255) := mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  -- the final estimate
  set A₀ : ℝ := (Kc : ℝ) * ((c.natAbs : ℝ) + 1)
  set A₁ : ℝ := (Kc : ℝ) * Cp * (3 : ℝ) ^ η₀
  have hA₁ : 0 ≤ A₁ := by positivity
  have hlim := (tendsto_rpow_neg_atTop (y := 1 - η₁) (by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * A₁ + 2) by positivity))
  filter_upwards [hev, hsmall, Filter.eventually_gt_atTop (2 * Kc * (c.natAbs + 1) + c.natAbs)]
    with N hN1 hN2 hN3
  have hNc : c.natAbs < N := by omega
  have hN1' : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hN0 : (0 : ℝ) < N := by linarith
  have hcount := card_shifted_le_box (d := 4 * 64) (c := c) N (Bf N) (hbox N hNc)
  -- the card bound in the box
  have hcard : (((Finset.Icc (-((Bf N : ℕ) : ℤ)) (Bf N) ×ˢ Finset.Icc (1 : ℤ) (Bf N) ×ˢ
      Finset.Icc (-((Bf N : ℕ) : ℤ)) (Bf N)).filter fun P : ℤ × ℤ × ℤ =>
        P.2.1 ^ (4 * 64) = P.1 ^ (4 * 64) + P.2.2 ^ (4 * 64) - c).card : ℝ) ≤
      Cp * (3 : ℝ) ^ η₀ * (N : ℝ) ^ η₁ := by
    refine hN1.trans ?_
    have hB0 : (0 : ℝ) ≤ (Bf N : ℝ) := Nat.cast_nonneg _
    have h1 : C * (Bf N : ℝ) ^ η₀ ≤ Cp * (Bf N : ℝ) ^ η₀ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : (Bf N : ℝ) ^ η₀ ≤ (3 * (N : ℝ) ^ ((256 : ℝ) / 255)) ^ η₀ :=
      Real.rpow_le_rpow hB0 (hBf_le N hN1') hη₀
    have h3 : (3 * (N : ℝ) ^ ((256 : ℝ) / 255)) ^ η₀ = (3 : ℝ) ^ η₀ * (N : ℝ) ^ η₁ := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le, hη₁def]
      congr 2
      ring
    have hCp : 0 ≤ Cp := le_max_right _ _
    calc C * (Bf N : ℝ) ^ η₀ ≤ Cp * (Bf N : ℝ) ^ η₀ := h1
      _ ≤ Cp * (3 * (N : ℝ) ^ ((256 : ℝ) / 255)) ^ η₀ := mul_le_mul_of_nonneg_left h2 hCp
      _ = Cp * (3 : ℝ) ^ η₀ * (N : ℝ) ^ η₁ := by rw [h3]; ring
  have hη₁pos : 0 < η₁ := by rw [hη₁def, hη₀def]; positivity
  have hne : (1 : ℝ) + -(1 - η₁) ≠ 0 := by
    rw [show (1 : ℝ) + -(1 - η₁) = η₁ by ring]
    exact ne_of_gt hη₁pos
  have hpowN : (N : ℝ) ^ η₁ = (N : ℝ) * (N : ℝ) ^ (-(1 - η₁)) := by
    rw [← Real.rpow_one_add' hN0.le hne, show (1 : ℝ) + -(1 - η₁) = η₁ by ring]
  simp only [Function.comp] at hN2
  have hkey : A₁ * (N : ℝ) ^ η₁ ≤ (N : ℝ) / 2 := by
    rw [hpowN]
    have h1 : A₁ * (N : ℝ) ^ (-(1 - η₁)) ≤ A₁ * (1 / (2 * A₁ + 2)) :=
      mul_le_mul_of_nonneg_left hN2.le hA₁
    have h2 : A₁ * (1 / (2 * A₁ + 2)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    calc A₁ * ((N : ℝ) * (N : ℝ) ^ (-(1 - η₁))) = (N : ℝ) * (A₁ * (N : ℝ) ^ (-(1 - η₁))) := by
          ring
      _ ≤ (N : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left (h1.trans h2) hN0.le
      _ = (N : ℝ) / 2 := by ring
  have hA₀ : A₀ < (N : ℝ) / 2 := by
    have : (2 * Kc * (c.natAbs + 1) + c.natAbs : ℕ) < N := hN3
    have h' : ((2 * Kc * (c.natAbs + 1) : ℕ) : ℝ) < N := by
      have : 2 * Kc * (c.natAbs + 1) < N := by omega
      exact_mod_cast this
    push_cast at h'
    simp only [A₀]
    linarith
  have hfinal : (Kc : ℝ) * (((Finset.range N).filter fun x : ℕ =>
      ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (x : ℤ) ^ (4 * 64) - c =
        (y : ℤ) ^ (4 * 64) - (z : ℤ) ^ (4 * 64)).card : ℝ) < N := by
    have h1 : (((Finset.range N).filter fun x : ℕ =>
        ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ (x : ℤ) ^ (4 * 64) - c =
          (y : ℤ) ^ (4 * 64) - (z : ℤ) ^ (4 * 64)).card : ℝ) ≤
        (c.natAbs : ℝ) + 1 + Cp * (3 : ℝ) ^ η₀ * (N : ℝ) ^ η₁ := by
      have := (Nat.cast_le (α := ℝ)).mpr hcount
      push_cast at this
      linarith
    have hK0 : (0 : ℝ) ≤ Kc := Nat.cast_nonneg _
    have h2 := mul_le_mul_of_nonneg_left h1 hK0
    have h3 : (Kc : ℝ) * ((c.natAbs : ℝ) + 1 + Cp * (3 : ℝ) ^ η₀ * (N : ℝ) ^ η₁) =
        A₀ + A₁ * (N : ℝ) ^ η₁ := by simp only [A₀, A₁]; ring
    calc _ ≤ _ := h2
      _ = A₀ + A₁ * (N : ℝ) ^ η₁ := h3
      _ < (N : ℝ) / 2 + (N : ℝ) / 2 := add_lt_add_of_lt_of_le hA₀ hkey
      _ = N := by ring
  exact_mod_cast hfinal

end MathlibExt.Combinatorics.AdditiveComplementPowers

namespace MathlibExt.Combinatorics.ErdosProblem477Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-477`), CC BY 4.0. -/
/-- **Erdős Problem 477.** The statement that there are a polynomial $f$ with integer
coefficients of degree at least $2$ and a set $A$ of integers such that for every integer $n$
there is exactly one pair $(a, b)$ with $a \in A$, $b = f(k)$ for some integer $k$, and
$n = a + b$. Only the pair is required to be unique, not the integer $k$. -/
def conjecture : Prop :=
  ∃ (f : Polynomial ℤ) (A : Set ℤ),
    (↑(2 : ℕ) : WithBot ℕ) ≤ Polynomial.degree f ∧
      ∀ n : ℤ, ∃! p : ℤ × ℤ, p.1 ∈ A ∧ p.2 ∈ Set.range (fun k : ℤ => Polynomial.eval k f) ∧ n =
        p.1 + p.2

-- Carried source audit `UM-00002137-Q001` (see the Moved/ record).

-- Moved from `OpenConjectures/Combinatorics/ErdosProblem477`.
/--
**Erdős Problem 477, as a statement to prove.**
The statement that there are a polynomial $f$ with integer coefficients of degree at least $2$ and a
set $A$ of integers such that for every integer $n$ there is exactly one pair $(a, b)$ with
$a \in A$, $b = f(k)$ for some integer $k$, and $n = a + b$.

Contrary to Erdős and Graham's expectation, GPT (prompted independently by L. Price and
pipeline-math) proved that such a set $A$ exists for $f(k) = k^d$ with every even $d \ge 6$.

Source:
T. F. Bloom, Erdős Problem #477, erdosproblems.com (live page, LaTeX source and forum threads
read 2026-10-22), https://www.erdosproblems.com/477.
-/
public theorem conjecture_holds : conjecture :=
  AdditiveComplementPowers.exists_of_shiftedPowerSparse (d := 4 * 64) ⟨2 * 64, by norm_num⟩
    (by norm_num) (AdditiveComplementPowers.shiftedPowerSparse_of_pos (by norm_num)
      AdditiveComplementPowers.shiftedPowerSparsePos_256)

end MathlibExt.Combinatorics.ErdosProblem477Wanted
