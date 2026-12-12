/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Combinatorics.CleanLatticeParallelogram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.CleanLatticeParallelogram.ConvergentVectors


/-!
# Distances of continued-fraction convergent vectors

For coprime natural numbers `1 ≤ a < n` and the least termination index `m` of `n/a`,
`convergentVec_dist_strictAnti` proves the initial distance bound and positivity of the last
pretermination distance when `0 < m`, and strict decrease for `i + 1 < m`. For `1 ≤ i` and
`i + 1 ≤ m`, integer points with `0 < β < a`, `0 < α < n`, and `β ≤ B_i`, excluding
`v_{i-1}` and `v_i`, have distance greater than that of `v_{i-1}`. The proof uses fractional
remainders and the lattice basis of consecutive convergent vectors.

Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship between
Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10
(arXiv:2401.04356).
-/

namespace MetaMathlibExt

open GenContFract
open GenContFract (of)

private def residual (x : ℚ) (j : ℕ) : ℚ :=
  x * ((of x).contsAux j).b - ((of x).contsAux j).a

private theorem remainder_exists (x : ℚ) (j : ℕ) (hj : ¬(of x).TerminatedAt j) :
    ∃ f : IntFractPair ℚ, IntFractPair.stream x j = some f ∧ 0 < f.fr ∧ f.fr < 1 := by
  have hs : IntFractPair.stream x (j + 1) ≠ none :=
    mt of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hj
  obtain ⟨f', hf'⟩ := Option.ne_none_iff_exists'.mp hs
  obtain ⟨f, hf, hne, _⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp hf'
  exact ⟨f, hf, (IntFractPair.nth_stream_fr_nonneg hf).lt_of_ne' hne,
    IntFractPair.nth_stream_fr_lt_one hf⟩

private theorem residual_step (x : ℚ) (j : ℕ) (f : IntFractPair ℚ)
    (hf : IntFractPair.stream x j = some f) (hpos : 0 < f.fr) :
    residual x (j + 1) = -f.fr * residual x j := by
  have hB : 0 < ((of x).contsAux (j + 1)).b := by
    have hh : j + 1 ≤ 1 ∨ ¬(of x).TerminatedAt (j + 1 - 2) := by
      cases j with
      | zero => exact Or.inl (by omega)
      | succ j =>
        right
        apply mt of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mp
        simp [hf]
    have hb := fib_le_of_contsAux_b (v := x) hh
    exact lt_of_lt_of_le (by exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos j))) hb
  have hp : 0 ≤ ((of x).contsAux j).b := zero_le_of_contsAux_b
  have hden : f.fr⁻¹ * ((of x).contsAux (j + 1)).b + ((of x).contsAux j).b ≠ 0 :=
    ne_of_gt (by positivity)
  have hx := compExactValue_correctness_of_stream_eq_some hf
  simp only [GenContFract.compExactValue, ne_of_gt hpos, ite_false, nextConts,
    nextNum, nextDen, one_mul] at hx
  have he := (eq_div_iff hden).mp hx
  field_simp [ne_of_gt hpos] at he
  dsimp [residual]
  nlinarith [he]

private theorem residual_nonzero (x : ℚ) (m : ℕ)
    (hm : IsLeast {k | (of x).TerminatedAt k} m) (j : ℕ) (hj : j ≤ m) :
    residual x j ≠ 0 := by
  induction j with
  | zero => simp [residual]
  | succ j ih =>
    obtain ⟨f, hf, hpos, _⟩ := remainder_exists x j (fun h => by
      have := hm.2 h
      omega)
    rw [residual_step x j f hf hpos]
    exact mul_ne_zero (neg_ne_zero.mpr (ne_of_gt hpos)) (ih (by omega))

private theorem fract_lt_half (x : ℚ) (hx : 1 < x) : Int.fract x < x / 2 := by
  by_cases h : x < 2
  · have hf : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr ⟨hx.le, by norm_num; exact h⟩
    rw [Int.fract, hf]
    norm_num
    linarith
  · have := Int.fract_lt_one x
    linarith

private theorem coefficient_error (B C e f : ℝ) (s t : ℤ) (hB : 0 < B) (hC : 0 < C)
    (hpos : 0 < (s : ℝ) * B + t * C) (hle : (s : ℝ) * B + t * C ≤ C)
    (hu : ¬(s = 1 ∧ t = 0)) (hv : ¬(s = 0 ∧ t = 1)) (hef : e * f < 0) :
    |e| < |(s : ℝ) * e + t * f| := by
  by_cases hs : s = 0
  · subst s
    simp only [Int.cast_zero, zero_mul, zero_add] at hpos hle
    have ht : t = 1 := by
      have htp : (0 : ℝ) < t := by nlinarith
      have htl : (t : ℝ) ≤ 1 := by nlinarith
      norm_cast at htp htl
      omega
    exact (hv ⟨rfl, ht⟩).elim
  by_cases ht : t = 0
  · subst t
    simp only [Int.cast_zero, zero_mul, add_zero] at hpos hle
    have hsp : 0 < s := by
      have : (0 : ℝ) < s := by nlinarith
      exact_mod_cast this
    have hs₂ : (2 : ℝ) ≤ s := by
      have : 2 ≤ s := by omega
      exact_mod_cast this
    rcases (or_comm.mp (mul_neg_iff.mp hef)) with ⟨he, _⟩ | ⟨he, _⟩
    · have hse : (s : ℝ) * e < 0 := by nlinarith
      simp only [Int.cast_zero, zero_mul, add_zero, abs_of_neg he, abs_of_neg hse]
      nlinarith
    · have hse : 0 < (s : ℝ) * e := by nlinarith
      simp only [Int.cast_zero, zero_mul, add_zero, abs_of_pos he, abs_of_pos hse]
      nlinarith
  rcases lt_or_gt_of_ne hs with hs | hs
  · have hs' : (s : ℝ) ≤ -1 := by exact_mod_cast (by omega : s ≤ -1)
    have ht' : (1 : ℝ) ≤ t := by
      have : (0 : ℝ) < t := by nlinarith
      have : 0 < t := by exact_mod_cast this
      exact_mod_cast (by omega : 1 ≤ t)
    rcases (or_comm.mp (mul_neg_iff.mp hef)) with ⟨he, hf⟩ | ⟨he, hf⟩
    · have hsum : 0 < (s : ℝ) * e + t * f := by nlinarith
      rw [abs_of_neg he, abs_of_pos hsum]
      nlinarith
    · have hsum : (s : ℝ) * e + t * f < 0 := by nlinarith
      rw [abs_of_pos he, abs_of_neg hsum]
      nlinarith
  · have hs' : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have ht' : (t : ℝ) ≤ -1 := by
      have htneg : t < 0 := by
        by_contra h
        have : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
        nlinarith
      exact_mod_cast (by omega : t ≤ -1)
    rcases (or_comm.mp (mul_neg_iff.mp hef)) with ⟨he, hf⟩ | ⟨he, hf⟩
    · have hsum : (s : ℝ) * e + t * f < 0 := by nlinarith
      rw [abs_of_neg he, abs_of_neg hsum]
      nlinarith
    · have hsum : 0 < (s : ℝ) * e + t * f := by nlinarith
      rw [abs_of_pos he, abs_of_pos hsum]
      nlinarith

@[expose] public section

/-- **Distances of the convergent vectors to the line $y = (n / a) x$.** Let $1 \le a < n$ be
coprime integers, let $n / a = [q_0; q_1, \dots, q_m]$ be the regular continued fraction of
$n / a$, where $m$ is the least index at which it terminates, and let $v_j = (B_j, A_j)$ be its
convergent vectors. For $p = (x, y) \in \mathbb{R}^2$ let $d(p) = |n x - a y| / \sqrt{n^2 + a^2}$
be the distance from $p$ to the line $y = (n / a) x$. Then: if $m \ge 1$, then
$d(v_0) < n / (2 \sqrt{n^2 + a^2})$ and $d(v_{m-1}) > 0$; for every natural number $i$ with
$i + 1 < m$ we have $d(v_{i+1}) < d(v_i)$, so the distances strictly decrease along
$v_0, v_1, \dots, v_{m-1}$; and for every $i$ with $1 \le i \le m - 1$, every lattice point
$(\beta, \alpha)$ with $0 < \beta < a$, $0 < \alpha < n$, $\beta \le B_i$ and
$(\beta, \alpha) \ne v_{i-1}, v_i$ satisfies $d(\beta, \alpha) > d(v_{i-1})$.

Source: Gabriel Khan, Mizan R. Khan, Riaz R. Khan, and Peng Zhao, *A Geometric Relationship
between Continued Fractions and Clean Lattice Parallelograms*, INTEGERS 26 (2026), Article A10,
Theorem 5 (`integers-2026-A10-thm-5`). -/
public theorem convergentVec_dist_strictAnti {a n m : ℕ} (ha : 1 ≤ a) (han : a < n)
    (hcop : Nat.Coprime a n)
    (hm : IsLeast {k | (GenContFract.of ((n : ℚ) / a)).TerminatedAt k} m) :
    let d : ℝ × ℝ → ℝ := fun p => |(n : ℝ) * p.1 - a * p.2| / √((n : ℝ) ^ 2 + a ^ 2)
    (0 < m → d (convergentVec ((n : ℚ) / a) 0) < n / (2 * √((n : ℝ) ^ 2 + a ^ 2)) ∧
        0 < d (convergentVec ((n : ℚ) / a) ((m : ℤ) - 1))) ∧
      (∀ i : ℕ, i + 1 < m →
        d (convergentVec ((n : ℚ) / a) ((i : ℤ) + 1)) < d (convergentVec ((n : ℚ) / a) i)) ∧
      ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m → ∀ β α : ℤ, 0 < β → β < a → 0 < α → α < n →
        (β : ℝ) ≤ (convergentVec ((n : ℚ) / a) i).1 →
        ((β : ℝ), (α : ℝ)) ≠ convergentVec ((n : ℚ) / a) ((i : ℤ) - 1) →
        ((β : ℝ), (α : ℝ)) ≠ convergentVec ((n : ℚ) / a) i →
        d (convergentVec ((n : ℚ) / a) ((i : ℤ) - 1)) < d ((β : ℝ), (α : ℝ))
 := by
  let x : ℚ := (n : ℚ) / a
  have haQ : 0 < (a : ℚ) := by exact_mod_cast (by omega : 0 < a)
  have haR : 0 < (a : ℝ) := by
    have hden : (x.den : ℤ) = a := by
      simpa [x] using Rat.den_div_eq_of_coprime
        (a := (n : ℤ)) (b := (a : ℤ)) (by exact_mod_cast (by omega : 0 < a))
        (by simpa using hcop.symm)
    have hpos : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
    rw [hden] at hpos
    exact_mod_cast hpos
  have hx : 1 < x := (lt_div_iff₀ haQ).mpr (by simpa using (show (a : ℚ) < n by exact_mod_cast han))
  let e : ℕ → ℝ := fun j => a * (residual x j : ℝ)
  have hnz (j : ℕ) (hj : j ≤ m) : e j ≠ 0 := by
    exact mul_ne_zero haR.ne' (by exact_mod_cast residual_nonzero x m hm j hj)
  have hstep (j : ℕ) (hj : j < m) :
      ∃ c : ℝ, 0 < c ∧ c < 1 ∧ e (j + 1) = -c * e j := by
    obtain ⟨f, hf, hp, hlt⟩ := remainder_exists x j (fun h => by
      have := hm.2 h
      omega)
    refine ⟨(f.fr : ℝ), by exact_mod_cast hp, by exact_mod_cast hlt, ?_⟩
    have he : (residual x (j + 1) : ℝ) = -(f.fr : ℝ) * (residual x j : ℝ) := by
      exact_mod_cast residual_step x j f hf hp
    dsimp [e]
    rw [he]
    ring
  have hconv (j : ℕ) :
      (n : ℝ) * (convergentVec x j).1 - a * (convergentVec x j).2 = e (j + 1) := by
    simp only [convergentVec, show (j : ℤ) ≠ -2 by omega,
      show (j : ℤ) ≠ -1 by omega, ite_false, Int.toNat_natCast]
    dsimp [e, residual]
    simp only [den_eq_conts_b, num_eq_conts_a, nth_cont_eq_succ_nth_contAux]
    push_cast
    dsimp [x]
    push_cast
    field_simp
  have hB (j : ℕ) (hj : j < m) : 0 < (convergentVec x j).1 := by
    have ht : j = 0 ∨ ¬(of x).TerminatedAt (j - 1) := by
      right
      intro h
      have := hm.2 h
      omega
    have hb := succ_nth_fib_le_of_nth_den (v := x) ht
    have hp : 0 < (of x).dens j :=
      lt_of_lt_of_le (by exact_mod_cast (Nat.fib_pos.mpr (Nat.succ_pos j))) hb
    simpa [convergentVec, show (j : ℤ) ≠ -2 by omega,
      show (j : ℤ) ≠ -1 by omega] using (show (0 : ℝ) < ((of x).dens j : ℝ) by
        exact_mod_cast hp)
  have hsqrt : 0 < √((n : ℝ) ^ 2 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
  intro d
  have hd (j : ℕ) : d (convergentVec x j) = |e (j + 1)| / √((n : ℝ) ^ 2 + a ^ 2) := by
    dsimp [d]
    rw [hconv]
  refine ⟨?_, ?_, ?_⟩
  · intro hmpos
    constructor
    · have hr : residual x 1 = Int.fract x := by
        change x * 1 - (⌊x⌋ : ℚ) = Int.fract x
        rw [mul_one]
        rfl
      have hepos : 0 ≤ e 1 := by
        dsimp [e]
        rw [hr]
        exact mul_nonneg haR.le (by exact_mod_cast Int.fract_nonneg x)
      have hehalf : |e 1| < (n : ℝ) / 2 := by
        rw [abs_of_nonneg hepos]
        dsimp [e]
        rw [hr]
        have hf : (a : ℚ) * Int.fract x < n / 2 := by
          have hxQ : x * a = n := div_mul_cancel₀ _ haQ.ne'
          nlinarith [mul_lt_mul_of_pos_left (fract_lt_half x hx) haQ]
        have hfR := (Rat.cast_lt (K := ℝ)).mpr hf
        simpa only [Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat] using hfR
      change d (convergentVec x (0 : ℕ)) < _
      rw [hd 0]
      calc
        |e 1| / √((n : ℝ) ^ 2 + a ^ 2) < (n / 2) / √((n : ℝ) ^ 2 + a ^ 2) :=
          (div_lt_div_iff_of_pos_right hsqrt).mpr hehalf
        _ = n / (2 * √((n : ℝ) ^ 2 + a ^ 2)) := by ring
    · have hidx : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
      rw [hidx, hd, Nat.sub_add_cancel (by omega : 1 ≤ m)]
      exact div_pos (abs_pos.mpr (hnz m le_rfl)) hsqrt
  · intro i hi
    obtain ⟨c, hc, hc₁, he⟩ := hstep (i + 1) hi
    have hp : 0 < |e (i + 1)| := abs_pos.mpr (hnz _ (by omega))
    have herr : |e (i + 2)| < |e (i + 1)| := by
      rw [show i + 2 = (i + 1) + 1 by omega, he, abs_mul, abs_neg, abs_of_pos hc]
      nlinarith
    rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by push_cast; rfl, hd, hd]
    exact (div_lt_div_iff_of_pos_right hsqrt).mpr herr
  · intro i hi him β α hβ hβa hα hαn hβB hpu hpv
    have hidx : (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) := by omega
    obtain ⟨s, t, hp⟩ := (convergentVec_parallelogram_latticePoints ha han hm
      (i := (i : ℤ) - 1) (by omega) (by omega)).2 ((β : ℝ), (α : ℝ))
      ⟨(β, α), rfl⟩
    rw [hidx, show ((i - 1 : ℕ) : ℤ) + 1 = (i : ℤ) by omega] at hp
    have hu : ¬(s = 1 ∧ t = 0) := by
      rintro ⟨rfl, rfl⟩
      simp only [Int.cast_one, Int.cast_zero, one_smul, zero_smul, add_zero] at hp
      apply hpu
      simpa only [hidx] using hp
    have hv : ¬(s = 0 ∧ t = 1) := by
      rintro ⟨rfl, rfl⟩
      simp only [Int.cast_zero, Int.cast_one, zero_smul, one_smul, zero_add] at hp
      exact hpv hp
    have hfirst : (β : ℝ) = s * (convergentVec x (i - 1 : ℕ)).1 +
        t * (convergentVec x i).1 := by
      simpa using congrArg Prod.fst hp
    have herr : (n : ℝ) * β - a * α = (s : ℝ) * e i + t * e (i + 1) := by
      have hsecond : (α : ℝ) = s * (convergentVec x (i - 1 : ℕ)).2 +
          t * (convergentVec x i).2 := by simpa using congrArg Prod.snd hp
      have hU : (n : ℝ) * (convergentVec x (i - 1 : ℕ)).1 -
          a * (convergentVec x (i - 1 : ℕ)).2 = e i := by
        simpa only [Nat.sub_add_cancel hi] using hconv (i - 1)
      rw [hfirst, hsecond]
      rw [← hconv i, ← hU]
      ring
    obtain ⟨c, hc, _, he⟩ := hstep i (by omega)
    have hprod : e i * e (i + 1) < 0 := by
      rw [he]
      have hsq : 0 < (e i) ^ 2 := sq_pos_of_ne_zero (hnz i (by omega))
      nlinarith
    have hdist := coefficient_error
      (convergentVec x (i - 1 : ℕ)).1 (convergentVec x i).1 (e i) (e (i + 1)) s t
      (hB _ (by omega)) (hB _ (by omega))
      (by rw [← hfirst]; exact_mod_cast hβ) (by rw [← hfirst]; exact hβB) hu hv hprod
    rw [hidx, hd, Nat.sub_add_cancel hi]
    dsimp [d]
    rw [herr]
    exact (div_lt_div_iff_of_pos_right hsqrt).mpr hdist

end

end MetaMathlibExt
