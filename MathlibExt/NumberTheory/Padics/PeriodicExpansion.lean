/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EventuallyPeriodicSequence
public import MathlibExt.NumberTheory.Padics.Expansion
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Rational numbers and periodic p-adic expansions

A $p$-adic integer has an eventually periodic $p$-adic expansion exactly when it is a rational
number, and a rational number of $p$-adic absolute value $1$ has a purely periodic expansion exactly
when it lies in the real interval $[-1, 0)$. The expansion is `PadicInt.padicExpansion` from
`MathlibExt/NumberTheory/Padics/Digits.lean`, and eventual periodicity is
`MetaMathlibExt.IsEventuallyPeriodic`.

## Main results

* `PadicInt.periodic_padicExpansion_iff`: a rational $r$ with $|r|_p = 1$ has a purely periodic
  $p$-adic expansion if and only if $-1 \le r < 0$.
* `PadicInt.isEventuallyPeriodic_padicExpansion_iff`: a $p$-adic integer has an eventually periodic
  $p$-adic expansion if and only if it is rational.
* `Padic.exists_ratCast_eq_iff_forall_isEventuallyPeriodic`: the same characterisation of the
  rationals inside $\mathbb{Q}_p$, reading the expansion of $x$ through the expansions of the
  $p$-adic integers $p^k x$.

The proof that rationals have eventually periodic expansions differs from the source's: the tails
$t_m$ in $a = a_m + p^m t_m$ (with $a_m$ the truncation below $p^m$) of a rational $a = u/D$ are of
the form $e_m/D$ with $|e_m| < |u| + D$, so two of them coincide.

## References

* K. Conrad, *The p-adic expansion of rational numbers*, expository note,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/rationalsinQp.pdf>, Theorem 2.1 (p. 2) and
  Theorem 3.1 (pp. 3–5).
-/

@[expose] public section

set_option autoImplicit false

open MetaMathlibExt

namespace PadicInt

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The truncation below $p^k$ is determined by a congruence.** Let $p$ be a prime,
$x \in \mathbb{Z}_p$, $k \ge 0$, and let $A < p^k$ be a natural number with
$x \equiv A \pmod{p^k \mathbb{Z}_p}$. Then $A$ is the approximation of $x$ modulo $p^k$, that is,
the unique natural number $a_k < p^k$ with $x \equiv a_k \pmod{p^k \mathbb{Z}_p}$. -/
theorem appr_eq_of_sub_mem_span {x : ℤ_[p]} {k A : ℕ} (hA : A < p ^ k)
    (h : x - A ∈ Ideal.span {(p : ℤ_[p]) ^ k}) : x.appr k = A := by
  have h1 := zmod_congr_of_sub_mem_span k x (x.appr k) A (appr_spec k x) h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rwa [Nat.mod_eq_of_lt (appr_lt x k), Nat.mod_eq_of_lt hA] at h1

/-- **Approximations of $A + p^m c$.** Let $p$ be a prime, $m \ge 0$, $A < p^m$ a natural number and
$c \in \mathbb{Z}_p$. For every $n \ge 0$, the approximation of $A + p^m c$ modulo $p^{m+n}$ is
$A + p^m c_n$, where $c_n$ is the approximation of $c$ modulo $p^n$. -/
theorem appr_natCast_add_pow_mul {A m : ℕ} (hA : A < p ^ m) (c : ℤ_[p]) (n : ℕ) :
    ((A : ℤ_[p]) + (p : ℤ_[p]) ^ m * c).appr (m + n) = A + p ^ m * c.appr n := by
  apply appr_eq_of_sub_mem_span
  · have hc := appr_lt c n
    calc A + p ^ m * c.appr n < p ^ m + p ^ m * c.appr n := by omega
      _ = p ^ m * (c.appr n + 1) := by ring
      _ ≤ p ^ m * p ^ n := Nat.mul_le_mul_left _ hc
      _ = p ^ (m + n) := (pow_add _ _ _).symm
  · have h := appr_spec n c
    rw [Ideal.mem_span_singleton] at h ⊢
    obtain ⟨d, hd⟩ := h
    refine ⟨d, ?_⟩
    push_cast
    rw [pow_add, mul_assoc, ← hd]
    ring

/-- **Digits of $A + p^m c$ past place $m$.** Let $p$ be a prime, $m \ge 0$, $A < p^m$ a natural
number and $c \in \mathbb{Z}_p$. For every $n \ge 0$, the $(m+n)$-th $p$-adic digit of $A + p^m c$
is the $n$-th $p$-adic digit of $c$. -/
theorem padicDigit_natCast_add_pow_mul {A m : ℕ} (hA : A < p ^ m) (c : ℤ_[p]) (n : ℕ) :
    padicDigit ((A : ℤ_[p]) + (p : ℤ_[p]) ^ m * c) (m + n) = padicDigit c n := by
  unfold padicDigit
  rw [show m + n + 1 = m + (n + 1) by omega, appr_natCast_add_pow_mul hA,
    appr_natCast_add_pow_mul hA, Nat.add_sub_add_left, ← Nat.mul_sub, pow_add,
    Nat.mul_div_mul_left _ _ (pow_pos hp.out.pos m)]

/-- **Splitting off the first $m$ digits.** Let $p$ be a prime, $a \in \mathbb{Z}_p$ and $m \ge 0$.
There is $c \in \mathbb{Z}_p$ with $a = a_m + p^m c$, where $a_m$ is the approximation of $a$
modulo $p^m$. -/
private theorem exists_eq_appr_add_pow_mul (a : ℤ_[p]) (m : ℕ) :
    ∃ c : ℤ_[p], a = (a.appr m : ℤ_[p]) + (p : ℤ_[p]) ^ m * c := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (appr_spec m a)
  exact ⟨c, by rw [← hc]; ring⟩

/-- **Digits of a tail.** Let $p$ be a prime, $a, c \in \mathbb{Z}_p$ and $m \ge 0$ with
$a = a_m + p^m c$, where $a_m$ is the approximation of $a$ modulo $p^m$. For every $n \ge 0$, the
$(m+n)$-th $p$-adic digit of $a$ is the $n$-th $p$-adic digit of $c$. -/
theorem padicDigit_add_eq_of_eq_appr_add {a c : ℤ_[p]} {m : ℕ}
    (h : a = (a.appr m : ℤ_[p]) + (p : ℤ_[p]) ^ m * c) (n : ℕ) :
    padicDigit a (m + n) = padicDigit c n := by
  conv_lhs => rw [h]
  exact padicDigit_natCast_add_pow_mul (appr_lt a m) c n

private theorem one_sub_pow_ne_zero {k : ℕ} (hk : 0 < k) : (1 : ℚ_[p]) - (p : ℚ_[p]) ^ k ≠ 0 := by
  have h1 : 1 < p ^ k := Nat.one_lt_pow hk.ne' hp.out.one_lt
  intro h
  have h2 : ((p ^ k : ℕ) : ℚ_[p]) = ((1 : ℕ) : ℚ_[p]) := by push_cast; linear_combination -h
  exact h1.ne' (Nat.cast_injective h2)

/-- A $p$-adic integer with $a = B + p^k a$ is $B/(1 - p^k)$. -/
private theorem coe_eq_div_of_eq {a : ℤ_[p]} {B k : ℕ} (hk : 0 < k)
    (h : a = (B : ℤ_[p]) + (p : ℤ_[p]) ^ k * a) :
    (a : ℚ_[p]) = (B : ℚ_[p]) / (1 - (p : ℚ_[p]) ^ k) := by
  rw [eq_div_iff (one_sub_pow_ne_zero hk)]
  have h' := congrArg ((↑) : ℤ_[p] → ℚ_[p]) h
  push_cast at h'
  linear_combination h'

private theorem padicDigit_eq_of_padicExpansion {a : ℤ_[p]} {m n : ℕ}
    (h : padicExpansion a m = padicExpansion a n) : padicDigit a m = padicDigit a n := by
  simpa using congrArg Fin.val h

/-- **Eventually periodic expansions are rational.** -/
private theorem exists_rat_of_isEventuallyPeriodic {a : ℤ_[p]}
    (h : IsEventuallyPeriodic (padicExpansion a)) : ∃ r : ℚ, (a : ℚ_[p]) = r := by
  obtain ⟨k, N, hk, hper⟩ := h
  obtain ⟨c, hc⟩ := exists_eq_appr_add_pow_mul a N
  obtain ⟨c', hc'⟩ := exists_eq_appr_add_pow_mul c k
  have hcc : c' = c := by
    apply eq_of_padicDigit_eq
    intro n
    rw [← padicDigit_add_eq_of_eq_appr_add hc' n, ← padicDigit_add_eq_of_eq_appr_add hc n,
      ← padicDigit_add_eq_of_eq_appr_add hc (k + n),
      show N + (k + n) = N + n + k by omega]
    exact padicDigit_eq_of_padicExpansion (hper (N + n) (by omega))
  rw [hcc] at hc'
  have hcq := coe_eq_div_of_eq hk hc'
  refine ⟨a.appr N + p ^ N * (c.appr k / (1 - p ^ k)), ?_⟩
  have haq := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hc
  push_cast at haq ⊢
  rw [haq, hcq]

/-- **Rationals have eventually periodic expansions.** -/
private theorem isEventuallyPeriodic_of_coe_eq_rat {a : ℤ_[p]} {r : ℚ} (ha : (a : ℚ_[p]) = r) :
    IsEventuallyPeriodic (padicExpansion a) := by
  set D : ℕ := r.den with hDdef
  set u : ℤ := r.num with hudef
  have hD0 : (D : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  -- `D * a = u` in `ℤ_[p]`.
  have hDa : (D : ℤ_[p]) * a = u := by
    rw [← coe_inj]
    push_cast
    rw [ha, hDdef, hudef]
    exact_mod_cast Rat.den_mul_eq_num r
  choose t ht using exists_eq_appr_add_pow_mul a
  -- Each `D * t m` is an integer `e` with `|e| < |u| + D`.
  have hbound : ∀ m, ∃ e : ℤ, (D : ℤ_[p]) * t m = e ∧ e ∈ Set.Ioo (-(|u| + D)) (|u| + D) := by
    intro m
    have hpm : (p : ℤ_[p]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hdiff : ((u - D * a.appr m : ℤ) : ℤ_[p]) = (p : ℤ_[p]) ^ m * (D * t m) := by
      have h := congrArg (fun x => (D : ℤ_[p]) * x) (ht m)
      push_cast
      rw [← hDa]
      linear_combination h
    obtain ⟨e, he⟩ := (pow_p_dvd_int_iff m _).mp ⟨_, hdiff⟩
    refine ⟨e, ?_, ?_⟩
    · apply mul_left_cancel₀ hpm
      rw [← hdiff, he]
      push_cast
      ring
    · have hlt : (a.appr m : ℤ) < (p : ℤ) ^ m := by exact_mod_cast appr_lt a m
      have hnn : (0 : ℤ) ≤ a.appr m := by positivity
      have hpos : (0 : ℤ) < (p : ℤ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
      have hone : (1 : ℤ) ≤ (p : ℤ) ^ m := hpos
      have hD : (0 : ℤ) < D := by exact_mod_cast r.den_pos
      have h1 := mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hone)
      have h2 := mul_pos hD (sub_pos.mpr hlt)
      have h3 := mul_nonneg hD.le hnn
      have habs : |u - D * a.appr m| < (|u| + D) * (p : ℤ) ^ m := by
        rw [abs_lt]
        constructor <;> nlinarith [neg_abs_le u, le_abs_self u]
      rw [he, abs_mul, abs_of_pos hpos, mul_comm] at habs
      have := lt_of_mul_lt_mul_right habs hpos.le
      exact abs_lt.mp this
  choose e he hemem using hbound
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m => (⟨e m, hemem m⟩ : Set.Ioo (-(|u| + (D : ℤ))) (|u| + D)))
  have hij' : e i = e j := congrArg Subtype.val hij
  -- Equal tails give equal digits from places `i` and `j` on.
  have htail : ∀ i j, e i = e j → ∀ n, padicDigit a (i + n) = padicDigit a (j + n) := by
    intro i j h n
    have htt : t i = t j := mul_left_cancel₀ hD0 (by rw [he, he, h])
    rw [padicDigit_add_eq_of_eq_appr_add (ht i), padicDigit_add_eq_of_eq_appr_add (ht j), htt]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨j - i, i, by omega, fun n hn => Fin.ext ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [padicExpansion_val]
    rw [show i + l + (j - i) = j + l by omega]
    exact (htail i j hij' l).symm
  · refine ⟨i - j, j, by omega, fun n hn => Fin.ext ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp only [padicExpansion_val]
    rw [show j + l + (i - j) = i + l by omega]
    exact htail i j hij' l

/-- **Rational numbers are exactly the eventually periodic $p$-adic expansions.** Let $p$ be a
prime and $a \in \mathbb{Z}_p$. The $p$-adic expansion of $a$ is eventually periodic if and only if
$a$ is a rational number.

Source: K. Conrad, *The p-adic expansion of rational numbers*, Theorem 3.1, for elements of
$\mathbb{Z}_p$. -/
theorem isEventuallyPeriodic_padicExpansion_iff (a : ℤ_[p]) :
    IsEventuallyPeriodic (padicExpansion a) ↔ ∃ r : ℚ, (a : ℚ_[p]) = r :=
  ⟨exists_rat_of_isEventuallyPeriodic, fun ⟨_, hr⟩ => isEventuallyPeriodic_of_coe_eq_rat hr⟩

/-- **Purely periodic $p$-adic expansions.** Let $p$ be a prime and $r$ a rational number with
$|r|_p = 1$, and let $a \in \mathbb{Z}_p$ be $r$. The $p$-adic expansion of $a$ is purely periodic,
that is, periodic with some period $k > 0$ from its first digit on, if and only if $-1 \le r < 0$.

Source: K. Conrad, *The p-adic expansion of rational numbers*, Theorem 2.1. -/
theorem periodic_padicExpansion_iff {r : ℚ} (hr : padicNorm p r = 1) {a : ℤ_[p]}
    (ha : (a : ℚ_[p]) = r) :
    (∃ k, 0 < k ∧ Function.Periodic (padicExpansion a) k) ↔ -1 ≤ r ∧ r < 0 := by
  constructor
  · rintro ⟨k, hk, hper⟩
    obtain ⟨c, hc⟩ := exists_eq_appr_add_pow_mul a k
    have hca : c = a := by
      apply eq_of_padicDigit_eq
      intro n
      rw [← padicDigit_add_eq_of_eq_appr_add hc n, add_comm]
      exact padicDigit_eq_of_padicExpansion (hper n)
    rw [hca] at hc
    have hq := coe_eq_div_of_eq hk hc
    rw [ha] at hq
    have hr' : r = (a.appr k : ℚ) / (1 - (p : ℚ) ^ k) := by
      apply Rat.cast_injective (α := ℚ_[p])
      rw [hq]
      push_cast
      rfl
    have hlt : (a.appr k : ℚ) + 1 ≤ (p : ℚ) ^ k := by exact_mod_cast Nat.succ_le_of_lt (appr_lt a k)
    have hone : (1 : ℚ) < (p : ℚ) ^ k := by
      exact_mod_cast Nat.one_lt_pow hk.ne' hp.out.one_lt
    have hden : (1 : ℚ) - (p : ℚ) ^ k < 0 := by linarith
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp at hr
    refine ⟨?_, lt_of_le_of_ne ?_ hr0⟩
    · rw [hr', le_div_iff_of_neg hden]
      linarith
    · rw [hr']
      exact div_nonpos_of_nonneg_of_nonpos (by positivity) hden.le
  · rintro ⟨hr1, hr0⟩
    set D : ℕ := r.den with hDdef
    have hDa : (D : ℤ_[p]) * a = r.num := by
      rw [← coe_inj]
      push_cast
      rw [ha, hDdef]
      exact_mod_cast Rat.den_mul_eq_num r
    -- `p` does not divide the denominator of `r`.
    have hpD : p.Coprime D := by
      rw [Nat.Prime.coprime_iff_not_dvd hp.out]
      rintro ⟨d, hd⟩
      have hdvd : (p : ℤ_[p]) ^ 1 ∣ (r.num : ℤ_[p]) :=
        ⟨d * a, by rw [← hDa, hd]; push_cast; ring⟩
      rw [pow_p_dvd_int_iff, pow_one] at hdvd
      have hcop := r.reduced
      have h1 : p ∣ r.num.natAbs := Int.natCast_dvd.mp hdvd
      have h2 : p ∣ r.den := ⟨d, hd⟩
      exact hp.out.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
    set k := Nat.totient D with hkdef
    have hk : 0 < k := Nat.totient_pos.mpr r.den_pos
    have hmod : p ^ k ≡ 1 [MOD D] := Nat.ModEq.pow_totient hpD
    have hone : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.out.pos
    obtain ⟨b, hb⟩ := (Nat.modEq_iff_dvd' hone).mp hmod.symm
    have hnum : r.num < 0 := Rat.num_neg.mpr hr0
    set N : ℕ := r.num.natAbs * b with hNdef
    have hNq : (N : ℚ) = r * (1 - (p : ℚ) ^ k) := by
      have hbq : (p : ℚ) ^ k - 1 = D * b := by exact_mod_cast hb
      have hnumq : (r.num : ℚ) = -(r.num.natAbs : ℚ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hnum), neg_neg]
      have hrD : r * D = r.num := by rw [hDdef]; exact Rat.mul_den_eq_num r
      rw [hNdef]
      push_cast
      linear_combination r * hbq + (b : ℚ) * hrD + (b : ℚ) * hnumq
    have hNlt : N < p ^ k := by
      have hpk : (1 : ℚ) < (p : ℚ) ^ k := by exact_mod_cast Nat.one_lt_pow hk.ne' hp.out.one_lt
      have : (N : ℚ) < (p : ℚ) ^ k := by rw [hNq]; nlinarith
      exact_mod_cast this
    have haN : a = (N : ℤ_[p]) + (p : ℤ_[p]) ^ k * a := by
      rw [← coe_inj]
      push_cast
      have hNq' : (N : ℚ_[p]) = (r : ℚ_[p]) * (1 - (p : ℚ_[p]) ^ k) := by
        have := congrArg (Rat.cast (K := ℚ_[p])) hNq
        push_cast at this
        exact this
      rw [ha, hNq']
      ring
    refine ⟨k, hk, fun n => Fin.ext ?_⟩
    simp only [padicExpansion_val]
    rw [add_comm]
    conv_lhs => rw [haN]
    exact padicDigit_natCast_add_pow_mul hNlt a n

end PadicInt

namespace Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- **Rational numbers in $\mathbb{Q}_p$ are those with eventually periodic expansions.** Let $p$
be a prime and $x \in \mathbb{Q}_p$. Then $x$ is a rational number if and only if, for every integer
$k$ and every $a \in \mathbb{Z}_p$ with $a = p^k x$, the $p$-adic expansion of $a$ is eventually
periodic.

Source: K. Conrad, *The p-adic expansion of rational numbers*, Theorem 3.1, where the expansion of
$x \in \mathbb{Q}_p$ is that of a $p$-adic integer $p^k x$ shifted by $k$ places. -/
theorem exists_ratCast_eq_iff_forall_isEventuallyPeriodic (x : ℚ_[p]) :
    (∃ r : ℚ, x = r) ↔ ∀ (k : ℤ) (a : ℤ_[p]), (a : ℚ_[p]) = (p : ℚ_[p]) ^ k * x →
      IsEventuallyPeriodic (PadicInt.padicExpansion a) := by
  constructor
  · rintro ⟨r, rfl⟩ k a ha
    rw [PadicInt.isEventuallyPeriodic_padicExpansion_iff]
    exact ⟨(p : ℚ) ^ k * r, by rw [ha]; push_cast; rfl⟩
  · intro h
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hnorm : ‖(p : ℚ_[p]) ^ (-x.valuation) * x‖ ≤ 1 := by
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
      rw [norm_mul, norm_zpow, Padic.norm_p, norm_eq_zpow_neg_valuation hx, inv_zpow',
        ← zpow_add₀ hpR.ne']
      simp
    obtain ⟨r, hr⟩ := (PadicInt.isEventuallyPeriodic_padicExpansion_iff
      ⟨_, hnorm⟩).mp (h (-x.valuation) ⟨_, hnorm⟩ rfl)
    refine ⟨(p : ℚ) ^ x.valuation * r, ?_⟩
    have hr' : (p : ℚ_[p]) ^ (-x.valuation) * x = r := hr
    push_cast
    rw [← hr', ← mul_assoc, ← zpow_add₀ hp0]
    simp

end Padic
