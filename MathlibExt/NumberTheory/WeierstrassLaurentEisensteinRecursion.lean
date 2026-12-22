/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# The Laurent coefficients of the Weierstrass function

## References

* J. S. Milne, *Elliptic Curves*, second edition, III, Exercise 3.23(b).
-/
open Filter Topology PowerSeries Finset
namespace PeriodPair
private abbrev S :=
  PowerSeries ℂ

private noncomputable abbrev J (f : ℂ → ℂ) : S :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ))

private lemma jc (a : ℂ) : J (fun _ => a) = C a := by
  ext n
  rw [coeff_mk, iteratedDeriv_const, coeff_C]; split <;> simp_all

private lemma jx (k : ℕ) : J (fun z => z ^ k) = X ^ k := by
  ext n
  rw [coeff_mk, iteratedDeriv_fun_pow_zero, coeff_X_pow]
  split <;> simp_all [Nat.factorial_ne_zero]

private lemma ja {f g : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (v : AnalyticAt ℂ g 0) :
    J (fun x => f x + g x) = J f + J g := by
  ext n
  rw [map_add, coeff_mk, coeff_mk, coeff_mk,
    iteratedDeriv_fun_add h.contDiffAt v.contDiffAt, add_div]

private lemma js {f g : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (v : AnalyticAt ℂ g 0) :
    J (fun x => f x - g x) = J f - J g := by
  ext n
  rw [map_sub, coeff_mk, coeff_mk, coeff_mk,
    iteratedDeriv_fun_sub h.contDiffAt v.contDiffAt, sub_div]

private lemma jm {f g : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (v : AnalyticAt ℂ g 0) :
    J (fun x => f x * g x) = J f * J g := by
  ext n
  rw [coeff_mk, iteratedDeriv_fun_mul h.contDiffAt v.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (J f) * coeff j (J g)),
    Finset.sum_div]
  apply sum_congr rfl; intro i hi; rw [coeff_mk, coeff_mk]
  have h' :
    (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) = n.factorial := by
    exact_mod_cast
      Nat.choose_mul_factorial_mul_factorial (by have := mem_range.mp hi; omega : i ≤ n)
  have nz (k : ℕ) : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  field_simp [nz]
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n - i) g 0) * h'

private lemma jp {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (n : ℕ) :
    J (fun z => f z ^ n) = (J f) ^ n := by
  induction n with
  | zero => simpa only [pow_zero, map_one] using jc 1
  | succ n ih =>
    simp only [pow_succ]
    rw [jm (f := fun z => f z ^ n) (g := f) (h.pow n) h, ih]

private lemma jd (f : ℂ → ℂ) : J (deriv f) = derivative (J f) := by
  ext n
  rw [coeff_derivative, coeff_mk, coeff_mk, ← iteratedDeriv_succ', Nat.factorial_succ]
  push_cast; field_simp

private noncomputable abbrev h (L : PeriodPair) :=
  L.weierstrassPExcept 0

private lemma eqJ (L : PeriodPair) :
    let R := J (h L)
    let A := (1 : S) + X ^ 2 * R
    let B := X ^ 3 * derivative R - 2
    B ^ 2 = 4 * A ^ 3 - C L.g₂ * X ^ 4 * A - C L.g₃ * X ^ 6 := by
  intro R A B; have an := L.analyticAt_weierstrassPExcept 0
  change AnalyticAt ℂ (h L) 0 at an
  have eq :
    (fun z : ℂ => (z ^ 3 * deriv (h L) z - 2) ^ 2) =ᶠ[𝓝 0] fun z =>
      4 * (1 + z ^ 2 * h L z) ^ 3 - L.g₂ * z ^ 4 * (1 + z ^ 2 * h L z) - L.g₃ * z ^ 6 := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases nz : z = 0
    · subst z; norm_num [h]
    · have nL : z ∉ L.lattice := fun he => hz ⟨he, nz⟩
      have d := L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hz
      have e := L.weierstrassPExcept_def (0 : L.lattice) z
      have v := L.derivWeierstrassPExcept_def (0 : L.lattice) z
      simp only [ZeroMemClass.coe_zero, zero_pow two_ne_zero, div_zero, zero_sub,
        sub_zero] at e v
      change (z ^ 3 * deriv (L.weierstrassPExcept 0) z - 2) ^ 2 = _; rw [d, v]
      dsimp only [h]; rw [e]; field_simp
      linear_combination z ^ 6 * (L.derivWeierstrassP_sq z nL)
  have ej :
    J (fun z : ℂ => (z ^ 3 * deriv (h L) z - 2) ^ 2) =
      J
        (fun z =>
          4 * (1 + z ^ 2 * h L z) ^ 3 - L.g₂ * z ^ 4 * (1 + z ^ 2 * h L z) -
            L.g₃ * z ^ 6) :=
    by ext n; rw [coeff_mk, coeff_mk, eq.iteratedDeriv_eq]
  have an' := an.deriv
  let A' (z : ℂ) := 1 + z ^ 2 * h L z; let B' (z : ℂ) := z ^ 3 * deriv (h L) z - 2
  have aA : AnalyticAt ℂ A' 0 := analyticAt_const.add ((analyticAt_id.pow 2).mul an)
  have aB : AnalyticAt ℂ B' 0 := ((analyticAt_id.pow 3).mul an').sub analyticAt_const
  have aJ : J A' = A := by
    change J (fun z : ℂ => 1 + z ^ 2 * h L z) = _
    rw [ja analyticAt_const
        (show AnalyticAt ℂ (fun z => z ^ 2 * h L z) 0 from (analyticAt_id.pow 2).mul an),
      jm (f := fun z : ℂ => z ^ 2) (analyticAt_id.pow 2) an, jx, jc, map_one]
  have bJ : J B' = B := by
    change J (fun z : ℂ => z ^ 3 * deriv (h L) z - 2) = _
    rw [js
        (show AnalyticAt ℂ (fun z => z ^ 3 * deriv (h L) z) 0 from
          (analyticAt_id.pow 3).mul an')
        analyticAt_const,
      jm (f := fun z : ℂ => z ^ 3) (analyticAt_id.pow 3) an', jx, jc, jd, map_ofNat]
  change
    J (fun z => B' z ^ 2) =
      J (fun z => 4 * A' z ^ 3 - L.g₂ * z ^ 4 * A' z - L.g₃ * z ^ 6) at ej
  have f1 : AnalyticAt ℂ (fun z => 4 * A' z ^ 3) 0 := analyticAt_const.mul (aA.pow 3)
  have f2 : AnalyticAt ℂ (fun z : ℂ => L.g₂ * z ^ 4) 0 :=
    analyticAt_const.mul (analyticAt_id.pow 4)
  have f3 : AnalyticAt ℂ (fun z : ℂ => L.g₃ * z ^ 6) 0 :=
    analyticAt_const.mul (analyticAt_id.pow 6)
  rw [jp aB,
    js (f := fun z => 4 * A' z ^ 3 - L.g₂ * z ^ 4 * A' z) (f1.sub (f2.mul aA)) f3,
    js f1 (g := fun z => L.g₂ * z ^ 4 * A' z) (f2.mul aA),
    jm (g := fun z => A' z ^ 3) analyticAt_const (aA.pow 3), jm f2 aA,
    jm (g := fun z : ℂ => z ^ 4) analyticAt_const (analyticAt_id.pow 4),
    jm (g := fun z : ℂ => z ^ 6) analyticAt_const (analyticAt_id.pow 6), jp aA, jc, jc,
    jc, jx, jx, bJ, aJ, map_ofNat] at ej
  exact ej

private lemma ode (L : PeriodPair) :
    let R := J (h L)
    2 * (X ^ 2 * derivative (derivative R)) =
      24 * R + 12 * X ^ 2 * R ^ 2 - C L.g₂ * X ^ 2 := by
  intro R; let A : S := 1 + X ^ 2 * R; let B : S := X ^ 3 * derivative R - 2
  let b := C L.g₂; let c := C L.g₃
  have eq : B ^ 2 = 4 * A ^ 3 - b * X ^ 4 * A - c * X ^ 6 := eqJ L
  have eq' := congrArg (derivative (R := ℂ)) eq
  have dA : derivative A = 2 * X * R + X ^ 2 * derivative R := by
    dsimp only [A]
    simp only [map_add, derivative_one, Derivation.leibniz, derivative_X_sq, smul_eq_mul,
      zero_add, map_ofNat]
    ring
  have dc2 : derivative (2 : S) = 0 := by
    rw [show (2 : S) = C (2 : ℂ) by rw [map_ofNat], derivative_C]
  have dc4 : derivative (4 : S) = 0 := by
    rw [show (4 : S) = C (4 : ℂ) by rw [map_ofNat], derivative_C]
  have dB : derivative B = 3 * X ^ 2 * derivative R + X ^ 3 * derivative (derivative R) :=
    by dsimp only [B]; simp [Derivation.leibniz, dc2]; ring
  have db : derivative b = 0 := derivative_C; have dc : derivative c = 0 := derivative_C
  simp only [map_sub, derivative_pow, Derivation.leibniz, smul_eq_mul, db, dc, dA, dB,
    derivative_X, dc4] at eq'
  have nzB : B ≠ 0 := by
    intro e; have ee := congrArg constantCoeff e
    simp only [B, map_sub, map_mul, map_pow, constantCoeff_X, zero_pow three_ne_zero,
      zero_mul, map_ofNat, map_zero] at ee
    norm_num at ee
  have reduced :
    2 * X * (3 * X ^ 2 * derivative R + X ^ 3 * derivative (derivative R)) - 6 * B =
      12 * A ^ 2 - b * X ^ 4 := by
    apply mul_left_cancel₀ nzB; dsimp only [A, B] at eq eq' ⊢
    linear_combination X * eq' - 6 * eq
  have res :
    2 * (X ^ 2 * derivative (derivative R)) = 24 * R + 12 * X ^ 2 * R ^ 2 - b * X ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : S) ≠ 0))
    dsimp only [A, B] at reduced; linear_combination reduced
  exact res

private noncomputable abbrev Acoef (L : PeriodPair) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (2 * (n : ℂ) + 1) * L.G (2 * n + 2)

private lemma raw (L : PeriodPair) (n : ℕ) :
    coeff n (J (h L)) = if n = 0 then 0 else ((n : ℂ) + 1) * L.G (n + 2) := by
  rw [coeff_mk, L.iteratedDeriv_weierstrassPExcept_self, L.sumInvPow_zero]
  split <;> simp_all [Nat.factorial_succ]
  field_simp [show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n]

private lemma evenC (L : PeriodPair) (n : ℕ) : coeff (2 * n) (J (h L)) = Acoef L n := by
  rw [raw]; simp [Acoef]

private lemma oddC (L : PeriodPair) (n : ℕ) : coeff (2 * n + 1) (J (h L)) = 0 := by
  rw [raw, L.G_eq_zero_of_odd _ (show Odd (2 * n + 1 + 2) from ⟨n + 1, by omega⟩)]; simp

private lemma evenSum (k : ℕ) (f : ℕ → ℂ) (hf : ∀ i, f (2 * i + 1) = 0) :
    ∑ i ∈ range (2 * k + 1), f i = ∑ j ∈ range (k + 1), f (2 * j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, sum_range_succ,
      sum_range_succ, ih, hf, add_zero, sum_range_succ (fun j => f (2 * j)) (k + 1)]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]

private lemma conv (L : PeriodPair) (n : ℕ) :
    coeff (2 * n) (J (h L) ^ 2) = ∑ j ∈ range (n + 1), Acoef L j * Acoef L (n - j) := by
  let R := J (h L)
  rw [pow_two, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i R * coeff j R)]
  rw [evenSum n (fun i => coeff i R * coeff (2 * n - i) R)
      (fun i => by rw [show coeff (2 * i + 1) R = 0 from oddC .., zero_mul])]
  apply sum_congr rfl; intro i hi
  rw [show 2 * n - 2 * i = 2 * (n - i) by omega, evenC, evenC]

private lemma recCoef (L : PeriodPair) (n : ℕ) (hn : 3 ≤ n) :
    ((2 * (n : ℂ)) * (2 * n - 1) - 12) * Acoef L n =
      6 * ∑ i ∈ range n, Acoef L i * Acoef L (n - 1 - i) := by
  let R := J (h L); let k := 2 * (n - 1); have e := congrArg (coeff (2 * n)) (ode L)
  change
    coeff (2 * n) (2 * (X ^ 2 * derivative (derivative R))) =
      coeff (2 * n) (24 * R + 12 * X ^ 2 * R ^ 2 - C L.g₂ * X ^ 2) at e
  have scale (a : ℕ) (f : S) : coeff (2 * n) ((a : S) * f) = (a : ℂ) * coeff (2 * n) f :=
    by rw [show (a : S) = C (a : ℂ) by rw [map_natCast], coeff_C_mul]
  have dx (f : S) : coeff (2 * n) (X ^ 2 * f) = coeff k f := by
    rw [show 2 * n = k + 2 by dsimp [k]; omega, coeff_X_pow_mul]
  rw [map_sub, map_add, show (12 : S) * X ^ 2 * R ^ 2 = 12 * (X ^ 2 * R ^ 2) by ring,
    show (2 : S) = C (2 : ℂ) by rw [map_ofNat],
    show (24 : S) = C (24 : ℂ) by rw [map_ofNat],
    show (12 : S) = C (12 : ℂ) by rw [map_ofNat], coeff_C_mul, coeff_C_mul, coeff_C_mul,
    dx, dx, coeff_derivative, coeff_derivative, coeff_C_mul, coeff_X_pow,
    ite_eq_right (by omega : 2 * n ≠ 2), mul_zero, sub_zero,
    show k + 1 + 1 = 2 * n by dsimp [k]; omega, evenC,
    show coeff k (R ^ 2) = _ from conv L (n - 1),
    Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  have ek : (k : ℂ) = 2 * (n : ℂ) - 2 := by
    dsimp [k]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  push_cast at e; rw [ek] at e; linear_combination e / 2

/-- **The Laurent coefficients of the Weierstrass function.**
Subtract the double pole at zero from the Weierstrass function of a complex lattice. Its odd
Taylor coefficients vanish, and its coefficient of degree $2n$ is $(2n+1)G_{2n+2}$ for
$n\ge1$. The first two are $g_2/20$ and $g_3/28$. Every subsequent coefficient is determined
by a convolution of the preceding ones. In particular $7G_8=3G_4^2$ and $11G_{10}=5G_4G_6$.

Source: posed as an exercise in J. S. Milne, [*Elliptic
Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second edition, III, Exercise 3.23(b),
p. 102, with Proposition 2.6, pp. 89–90. The all-order recurrence and the two higher-weight
identities are derived here.
-/
public theorem weierstrass_laurent_coefficients_eisenstein_recursion (L : PeriodPair) :
    let H := L.weierstrassPExcept 0
    let a (n : ℕ) := iteratedDeriv (2 * n) H 0 / ((2 * n).factorial : ℂ)
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), L.weierstrassP z = 1 / z ^ 2 + H z) ∧
      HasFPowerSeriesAt H
          (FormalMultilinearSeries.ofScalars ℂ
            (fun i : ℕ => if i = 0 then 0 else ((i : ℂ) + 1) * L.G (i + 2)))
          0 ∧
        a 0 = 0 ∧
          (∀ n, 0 < n → a n = (2 * (n : ℂ) + 1) * L.G (2 * n + 2)) ∧
            (∀ n, iteratedDeriv (2 * n + 1) H 0 = 0) ∧
              a 1 = L.g₂ / 20 ∧
                a 2 = L.g₃ / 28 ∧
                  (∀ n : ℕ,
                      3 ≤ n →
                        ((2 * (n : ℂ)) * (2 * n - 1) - 12) * a n =
                          6 * ∑ i ∈ range n, a i * a (n - 1 - i)) ∧
                    7 * L.G 8 = 3 * (L.G 4) ^ 2 ∧ 11 * L.G 10 = 5 * L.G 4 * L.G 6 := by
  intro H a
  have ac : a = Acoef L :=
    funext fun n =>
      (show a n = coeff (2 * n) (J (h L)) by rw [coeff_mk]).trans (evenC L n)
  rw [ac]; refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, recCoef L, ?_, ?_⟩
  · apply Eventually.of_forall; intro z
    have e := L.weierstrassPExcept_def (0 : L.lattice) z
    simp only [ZeroMemClass.coe_zero, zero_pow two_ne_zero, div_zero, sub_zero,
      zero_sub] at e
    change _ = 1 / z ^ 2 + L.weierstrassPExcept 0 z; linear_combination -e
  · simpa [H] using L.hasFPowerSeriesAt_weierstrassPExcept 0
  · intro n hn; simp [Acoef, hn.ne']
  · intro n; have e := oddC L n; rw [coeff_mk, div_eq_zero_iff] at e
    exact e.resolve_right (by exact_mod_cast Nat.factorial_ne_zero _)
  · norm_num [Acoef, g₂]; ring
  · norm_num [Acoef, g₃]; ring
  · have e := recCoef L 3 (by decide); norm_num [Acoef, Finset.sum_range_succ] at e
    linear_combination e / 18
  · have e := recCoef L 4 (by decide); norm_num [Acoef, Finset.sum_range_succ] at e
    linear_combination e / 36


end PeriodPair
