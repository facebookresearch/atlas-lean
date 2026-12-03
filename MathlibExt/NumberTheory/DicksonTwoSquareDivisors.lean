/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.SqrtNeg2Count
public import MathlibExt.NumberTheory.ShiftedFloorThresholdCounts
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Dickson's divisor formula for `x ^ 2 + 2 * y ^ 2` in terms of divisors modulo 8

`MetaMathlibExt.card_sq_add_two_mul_sq_eq` restates `SumSquares.x2_add_two_sq_count` by writing
the character sum over the divisors of `n` as a signed count of the divisors in the residue
classes `1`, `3`, `5` and `7` modulo `8`, and the pair count as `Nat.card`. Summing these shells
gives the lattice-point count in the closed ellipse for natural $n$. The cases $n=0,1,2,5$
have explicit values; the shifted residue-count formula applies outside $n=1,2,5$.

## References

- Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences 27 (2024), Article 24.2.5, Proposition 48 and
  Corollary 49 (p. 36). https://cs.uwaterloo.ca/journals/JIS/VOL27/Shor/shor3.pdf
- L. E. Dickson, *Introduction to the Theory of Numbers*, Dover, 1957 (divisor formula).
- The shell summation follows `card_disc_eq_sum` in
  `MathlibExt.NumberTheory.RoundedQuotientLatticeDisc`. The partition uses `Equiv.sigmaFiberEquiv`.
-/

namespace MetaMathlibExt

open Finset

private lemma sum_chi_eight (n : ℕ) : ∑ d ∈ n.divisors, ZMod.χ₈' (d : ZMod 8) =
    ((n.divisors.filter (fun d : ℕ => d % 8 = 1)).card : ℤ) +
      (n.divisors.filter (fun d : ℕ => d % 8 = 3)).card -
      (n.divisors.filter (fun d : ℕ => d % 8 = 5)).card -
      (n.divisors.filter (fun d : ℕ => d % 8 = 7)).card := by
  simp only [Finset.card_filter]
  push_cast
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [ZMod.χ₈'_nat_eq_if_mod_eight]
  split_ifs <;> omega

/-- **Dickson's divisor formula for $x^2 + 2y^2$.** For every integer $n \ge 1$, the number of
pairs $(x, y) \in \mathbb{Z}^2$ with $x^2 + 2y^2 = n$ equals
$2\,(d_1(n) + d_3(n) - d_5(n) - d_7(n))$, where $d_r(n)$ denotes the number of positive divisors
$d$ of $n$ with $d \equiv r \pmod 8$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Proposition 48 (`jis-2024-24.2.5-prop-48`). -/
public theorem card_sq_add_two_mul_sq_eq (n : ℕ) (hn : 0 < n) :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = n} : ℤ) =
      2 * (((n.divisors.filter (fun d : ℕ => d % 8 = 1)).card : ℤ) +
        (n.divisors.filter (fun d : ℕ => d % 8 = 3)).card -
        (n.divisors.filter (fun d : ℕ => d % 8 = 5)).card -
        (n.divisors.filter (fun d : ℕ => d % 8 = 7)).card) := by
  have h := SumSquares.x2_add_two_sq_count n hn
  rw [sum_chi_eight] at h
  rw [Nat.card_eq_fintype_card]
  exact h

private abbrev EllipseShell (j : ℕ) := {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 = (j : ℤ)}

private def ellipseEquivSigma (n : ℕ) :
    {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (n : ℤ)} ≃ (j : Fin (n + 1)) × EllipseShell j := by
  let radius (p : {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (n : ℤ)}) : Fin (n + 1) :=
    ⟨(p.1.1 ^ 2 + 2 * p.1.2 ^ 2).toNat, by have := p.2; omega⟩
  refine (Equiv.sigmaFiberEquiv radius).symm.trans (Equiv.sigmaCongrRight fun j => ?_)
  refine (Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans (Equiv.subtypeEquivRight ?_)
  intro p
  constructor
  · rintro ⟨_, hj⟩
    have h : 0 ≤ p.1 ^ 2 + 2 * p.2 ^ 2 := by positivity
    have he := congrArg (fun k : Fin (n + 1) => (k.val : ℤ)) hj
    simpa only [radius, Int.toNat_of_nonneg h] using he
  · intro h
    refine ⟨h.le.trans (by have := j.isLt; omega), Fin.ext ?_⟩
    simp only [radius, h, Int.toNat_natCast]

private lemma card_ellipse_shell_zero : Nat.card (EllipseShell 0) = 1 := by
  let : Unique (EllipseShell 0) :=
    { default := ⟨(0, 0), by simp⟩
      uniq p := by
        have hp := p.property
        change p.val.1 ^ 2 + 2 * p.val.2 ^ 2 = 0 at hp
        have hx : p.val.1 ^ 2 = 0 := by nlinarith only [hp, sq_nonneg p.val.1, sq_nonneg p.val.2]
        have hy : p.val.2 ^ 2 = 0 := by nlinarith only [hp, sq_nonneg p.val.1, sq_nonneg p.val.2]
        exact Subtype.ext (Prod.ext (by simpa [pow_two] using hx) (by simpa [pow_two] using hy)) }
  exact Nat.card_unique

private abbrev chi (d : ℕ) : ℤ := ZMod.χ₈' (d : ZMod 8)

private lemma card_ellipse_eq_sum (n : ℕ) :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (n : ℤ)} : ℤ) =
      1 + 2 * ∑ j ∈ Icc 1 n, ∑ d ∈ j.divisors, chi d := by
  have hrange : range (n + 1) = insert 0 (Icc 1 n) := by
    ext j
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [Nat.card_congr (ellipseEquivSigma n), Nat.card_sigma,
    Fin.sum_univ_eq_sum_range (fun j => Nat.card (EllipseShell j)),
    hrange, sum_insert (by simp : (0 : ℕ) ∉ Icc 1 n), card_ellipse_shell_zero]
  push_cast
  rw [mul_sum]
  apply congrArg (1 + ·)
  refine sum_congr rfl fun j hj => ?_
  rw [card_sq_add_two_mul_sq_eq j (mem_Icc.mp hj).1, sum_chi_eight]

-- Count positive factor pairs first by their product and then by their first coordinate.
private lemma sum_divisors_eq_sum_quotient (n : ℕ) (f : ℕ → ℤ) :
    (∑ j ∈ Icc 1 n, ∑ d ∈ j.divisors, f d) = ∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / k), f d := by
  classical
  calc
    _ = ∑ j ∈ Icc 1 n, ∑ p ∈ j.divisorsAntidiagonal, f p.2 := by
      refine sum_congr rfl fun j _ => ?_
      rw [← Nat.map_div_left_divisors, sum_map]
      rfl
    _ = ∑ p ∈ (Icc 1 n).biUnion Nat.divisorsAntidiagonal, f p.2 := by
      rw [sum_biUnion]
      intro i _ j _ hij
      exact disjoint_left.mpr fun p hi hj => hij ((Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp hj).1)
    _ = ∑ p ∈ ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun p => p.1 * p.2 ≤ n), f p.2 := by
      congr 1
      ext ⟨k, d⟩
      simp only [mem_biUnion, mem_filter, mem_product, mem_Icc, Nat.mem_divisorsAntidiagonal]
      constructor
      · rintro ⟨_, ⟨hj, hjn⟩, rfl, _⟩
        have hk : 1 ≤ k := by by_contra! h; interval_cases k; simp at hj
        have hd : 1 ≤ d := by by_contra! h; interval_cases d; simp at hj
        exact ⟨⟨⟨hk, (Nat.le_mul_of_pos_right k hd).trans hjn⟩,
          ⟨hd, (Nat.le_mul_of_pos_left d hk).trans hjn⟩⟩, hjn⟩
      · rintro ⟨⟨⟨hk, _⟩, hd, _⟩, hkn⟩
        exact ⟨k * d, ⟨Nat.mul_pos hk hd, hkn⟩, rfl, (Nat.mul_pos hk hd).ne'⟩
    _ = _ := by
      rw [sum_filter, sum_product]
      refine sum_congr rfl fun k hk => ?_
      rw [← sum_filter]
      congr 1
      have hk' := (mem_Icc.mp hk).1
      ext d
      simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hk', Nat.mul_comm d k]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
        ⟨⟨h.1, (Nat.le_mul_of_pos_left d hk').trans h.2⟩, h.2⟩⟩

private lemma sum_chi_Icc (q : ℕ) :
    ∑ d ∈ Icc 1 q, chi d = ((((q + 3) / 4 % 2 : ℕ) : ℤ) + ((q + 1) / 4 % 2 : ℕ)) := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _), ih, chi, ZMod.χ₈'_nat_eq_if_mod_eight]
    have h : q % 8 < 8 := Nat.mod_lt _ (by decide)
    interval_cases hq : q % 8 <;> split_ifs <;> omega

private def parityCount (a n K : ℕ) : ℕ :=
  ((Icc 1 K).filter (fun k => (n / k + a) / 4 % 2 = 1)).card

private lemma sum_chi_quotient (n : ℕ) :
    (∑ k ∈ Icc 1 n, ∑ d ∈ Icc 1 (n / k), chi d) =
      (parityCount 3 n n : ℤ) + parityCount 1 n n := by
  simp_rw [sum_chi_Icc]
  rw [sum_add_distrib]
  congr 1 <;> {
    rw [parityCount, ← sum_boole]
    apply sum_congr rfl
    intro k _
    split_ifs <;> omega }

private lemma parityCount_tail {a n K : ℕ} (ha : a < 4) (hK : n ≤ 4 * K)
    (hcut : K ≤ n / (4 - a)) :
    parityCount a n n = parityCount a n K + (n / (4 - a) - K) := by
  have hpos : 0 < 4 - a := by omega
  have hle : n / (4 - a) ≤ n := Nat.div_le_self _ _
  have htail {k : ℕ} (hk : K < k) : (n / k + a) / 4 % 2 = 1 ↔ k ≤ n / (4 - a) := by
    have hk' : 0 < k := by omega
    have hn : n / k < 4 := (Nat.div_lt_iff_lt_mul hk').mpr (by omega)
    have hsmall : (n / k + a) / 4 < 2 := by omega
    have hadd : a + (4 - a) = 4 := by omega
    rw [Nat.mod_eq_of_lt hsmall, Nat.le_div_iff_mul_le hpos, Nat.mul_comm,
      ← Nat.le_div_iff_mul_le hk']
    omega
  have hsplit : (Icc 1 n).filter (fun k => (n / k + a) / 4 % 2 = 1) =
      (Icc 1 K).filter (fun k => (n / k + a) / 4 % 2 = 1) ∪ Ioc K (n / (4 - a)) := by
    ext k
    simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]
    by_cases hk : K < k
    · rw [htail hk]
      omega
    · omega
  unfold parityCount
  rw [hsplit, card_union_of_disjoint, Nat.card_Ioc]
  exact disjoint_left.mpr fun _ hk ht =>
    (mem_Ioc.mp ht).1.not_ge (mem_Icc.mp (mem_filter.mp hk).1).2

private lemma parityCount_eq_shifted (a n K : ℕ)
    (hK : (K : ℝ) - Int.fract (-(n : ℝ) / 4) = n / 4) :
    parityCount a n K =
      shiftedFloorResidueCount K (a / (4 : ℝ)) (Int.fract (-(n : ℝ) / 4)) 1 2 := by
  have he := shiftedFloorResidueCount_eq_card_filter_nat_div K n a 4 (by decide) _ hK 1 2
  simp only [Nat.cast_ofNat] at he
  rw [he, parityCount]
  congr 1
  apply filter_congr
  intro k hk
  have hk' := (mem_Icc.mp hk).1
  have hdiv : (n + a * k) / (4 * k) = (n / k + a) / 4 := by
    rw [Nat.mul_comm 4 k, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hk']
  rw [hdiv]
  rw [Int.ModEq, Int.one_emod_two]
  change _ ↔ (↑((n / k + a) / 4) : ℤ) % ↑(2 : ℕ) = ↑(1 : ℕ)
  exact_mod_cast Iff.rfl

private lemma ceil_quarter (n : ℕ) : ⌈(n : ℝ) / 4⌉₊ = (n + 3) / 4 := by
  have h : ⌈(n : ℝ) / 4⌉ = (↑((n + 3) / 4 : ℕ) : ℤ) := by
    rw [Int.ceil_eq_iff, Int.cast_natCast]
    constructor
    · have h : 4 * ((↑((n + 3) / 4 : ℕ) : ℤ) - 1) < n := by omega
      linarith only [show 4 * ((↑((n + 3) / 4 : ℕ) : ℝ) - 1) < n by exact_mod_cast h]
    · have h : (n : ℤ) ≤ 4 * ↑((n + 3) / 4 : ℕ) := by omega
      linarith only [show (n : ℝ) ≤ 4 * ↑((n + 3) / 4 : ℕ) by exact_mod_cast h]
  simpa only [Int.ceil_toNat, Int.toNat_natCast] using congrArg Int.toNat h

private lemma ceil_quarter_sub_fract (n : ℕ) :
    ((⌈(n : ℝ) / 4⌉₊ : ℕ) : ℝ) - Int.fract (-(n : ℝ) / 4) = n / 4 := by
  have hnonneg : 0 ≤ (n : ℝ) / 4 := by positivity
  have hz : (0 : ℤ) ≤ ⌈(n : ℝ) / 4⌉ := by simpa using Int.ceil_mono hnonneg
  have hcast : (↑⌈(n : ℝ) / 4⌉₊ : ℤ) = ⌈(n : ℝ) / 4⌉ := by
    rw [← Int.ceil_toNat, Int.toNat_of_nonneg hz]
  rw [Int.fract, show -(n : ℝ) / 4 = -((n : ℝ) / 4) by ring, Int.floor_neg, Int.cast_neg,
    ← hcast, Int.cast_natCast]
  ring

private lemma card_ellipse_eq_parityCount (n : ℕ) :
    (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (n : ℤ)} : ℤ) =
      1 + 2 * ((parityCount 3 n n : ℤ) + parityCount 1 n n) := by
  rw [card_ellipse_eq_sum, sum_divisors_eq_sum_quotient, sum_chi_quotient]

/-- **Lattice points in the ellipse $x^2 + 2y^2 \le n$.** For a natural number $n$, let $F(n)$ be
the number of pairs $(x, y) \in \mathbb{Z}^2$ with $x^2 + 2y^2 \le n$, and let
$\mathcal{N}_{N,\alpha,\nu,r,m}$ be the number of $k \in \{1, \dots, N\}$ with
$\lfloor (N - \nu)/k + \alpha \rfloor \equiv r \pmod m$. Then $F(0) = 1$, $F(1) = 3$,
$F(2) = 5$ and $F(5) = 11$. For every natural number $n \notin \{1, 2, 5\}$, writing
$N = \lceil n/4 \rceil$ and $\theta = \{-n/4\}$ for the fractional part of $-n/4$,
$F(n) = 1 + 2\,\mathcal{N}_{N,3/4,\theta,1,2} + 2\,\mathcal{N}_{N,1/4,\theta,1,2} +
2n + 2\lfloor n/3 \rfloor - 4N$. This formula includes $n = 0$, where both sides are $1$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 49 (`jis-2024-24.2.5-cor-49`). -/
public theorem card_sq_add_two_mul_sq_ellipse_eq :
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 0} = 1 ∧
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 1} = 3 ∧
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 2} = 5 ∧
    Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ 5} = 11 ∧
    ∀ n : ℕ, n ≠ 1 → n ≠ 2 → n ≠ 5 →
      (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ n} : ℤ) =
        1 + 2 * shiftedFloorResidueCount ⌈(n : ℝ) / 4⌉₊ (3 / 4)
            (Int.fract (-(n : ℝ) / 4)) 1 2 +
          2 * shiftedFloorResidueCount ⌈(n : ℝ) / 4⌉₊ (1 / 4)
            (Int.fract (-(n : ℝ) / 4)) 1 2 +
          2 * n + 2 * (n / 3 : ℕ) - 4 * ⌈(n : ℝ) / 4⌉₊ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(0 : ℕ) : ℤ)} : ℤ) =
        (↑(1 : ℕ) : ℤ) by rw [card_ellipse_eq_parityCount]; decide +kernel)
  · exact_mod_cast (show (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(1 : ℕ) : ℤ)} : ℤ) =
        (↑(3 : ℕ) : ℤ) by rw [card_ellipse_eq_parityCount]; decide +kernel)
  · exact_mod_cast (show (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(2 : ℕ) : ℤ)} : ℤ) =
        (↑(5 : ℕ) : ℤ) by rw [card_ellipse_eq_parityCount]; decide +kernel)
  · exact_mod_cast (show (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (↑(5 : ℕ) : ℤ)} : ℤ) =
        (↑(11 : ℕ) : ℤ) by rw [card_ellipse_eq_parityCount]; decide +kernel)
  · intro n hn₁ hn₂ hn₅
    let K := ⌈(n : ℝ) / 4⌉₊
    change (Nat.card {p : ℤ × ℤ // p.1 ^ 2 + 2 * p.2 ^ 2 ≤ (n : ℤ)} : ℤ) =
      1 + 2 * shiftedFloorResidueCount K (3 / 4) (Int.fract (-(n : ℝ) / 4)) 1 2 +
        2 * shiftedFloorResidueCount K (1 / 4) (Int.fract (-(n : ℝ) / 4)) 1 2 +
        2 * n + 2 * (n / 3 : ℕ) - 4 * K
    have hK : K = (n + 3) / 4 := ceil_quarter n
    have hK' : n ≤ 4 * K := by omega
    have hcut₃ : K ≤ n / (4 - 3) := by omega
    have hcut₁ : K ≤ n / (4 - 1) := by omega
    rw [card_ellipse_eq_parityCount, parityCount_tail (by decide : 3 < 4) hK' hcut₃,
      parityCount_tail (by decide : 1 < 4) hK' hcut₁,
      parityCount_eq_shifted 3 n K (ceil_quarter_sub_fract n),
      parityCount_eq_shifted 1 n K (ceil_quarter_sub_fract n)]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    omega

end MetaMathlibExt
