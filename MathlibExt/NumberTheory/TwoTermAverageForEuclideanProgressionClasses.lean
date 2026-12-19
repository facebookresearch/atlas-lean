/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DivisorSummatoryAsymptotic
public import MathlibExt.NumberTheory.LSeries.UnitaryDivisorPowers
public import MathlibExt.NumberTheory.RepetendTable.UnitSquares
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! # A two-term average of Euclidean progression classes -/

namespace MetaMathlibExt
namespace EuclideanProgressionMean
open Finset ArithmeticFunction Filter Real
private abbrev E (n : ℕ) :=
  ((range n).filter fun j ↦ j.Coprime n ∧ j ^ 2 ≡ 1 [MOD n]).card

private abbrev w (n : ℕ) :=
  2 ^ n.primeFactors.card

private abbrev oddN (n : ℕ) :=
  (n.primeFactors.filter Odd).card

private lemma formula (n : ℕ) (N : 0 < n) :
    E n = 2 ^ (oddN n + min 2 (n.factorization 2 - 1)) := by
  let v := min 2 (n.factorization 2 - 1);
  let f (p : ℕ) := (if Odd p then 2 else 1) * (if p = 2 then 2 ^ v else 1)
  have V : ∏ p ∈ n.primeFactors, f p = 2 ^ (oddN n + v) := by
    change (∏ p ∈ n.primeFactors, (if Odd p then 2 else 1) * (if p = 2 then 2 ^ v else 1)) = _
    rw [prod_mul_distrib, ← prod_filter, prod_const, prod_ite_eq', pow_add];
    by_cases H : 2 ∈ n.primeFactors
    · simp [H, oddN]
    · have D : ¬2 ∣ n := fun h ↦ H (Nat.mem_primeFactors.mpr ⟨by decide, h, N.ne'⟩);
      simp [v, Nat.factorization_eq_zero_of_not_dvd D, H, oddN]
  have bound : 2 ^ (oddN n + v) ≤ n.totient := by
    rw [← V, Nat.totient_eq_prod_factorization N.ne', Finsupp.prod,
      Nat.support_factorization];
    apply Finset.prod_le_prod; intro p P; have hp := Nat.prime_of_mem_primeFactors P;
    have K := hp.factorization_pos_of_dvd N.ne' (Nat.dvd_of_mem_primeFactors P);
    rcases eq_or_ne p 2 with rfl | H
    · change (if Odd 2 then 2 else 1) * (if (2 : ℕ) = 2 then 2 ^ v else 1) ≤ _
      simp only [show ¬Odd (2 : ℕ) by decide, ite_false, ite_true, one_mul,
        show (2 : ℕ) - 1 = 1 by decide, mul_one]
      exact Nat.pow_le_pow_right (by decide) (min_le_right ..)
    · have L : 2 ≤ p - 1 := by have := hp.two_le; omega
      have M : 0 < p ^ (n.factorization p - 1) := pow_pos hp.pos _;
      simp [f, H, hp.odd_of_ne_two H]; nlinarith
  let S := (range n).filter (fun j ↦ j.Coprime n);
  have T : S.card = n.totient := by
    rw [Nat.totient_eq_card_coprime];
    apply congrArg Finset.card; ext j; simp [S, Nat.coprime_comm]
  have W := card_filter_add_card_filter_not (s := S) (fun j ↦ j ^ 2 ≡ 1 [MOD n]); rw [T] at W;
  simp only [S, filter_filter] at W; have C := card_coprime_not_sq_modEq_one n N;
  change E n + _ = n.totient at W; rw [C] at W;
  change E n + (n.totient - 2 ^ (oddN n + v)) = n.totient at W; change E n = 2 ^ (oddN n + v);
  omega

private lemma cardU (n : ℕ) (N : 0 < n) : Nat.card { u : (ZMod n)ˣ // u ^ 2 = 1 } = E n := by
  classical
  let _ : NeZero n := ⟨N.ne'⟩; rw [Nat.card_eq_fintype_card, Fintype.card_subtype];
  apply card_bij (fun u _ ↦ u.val.val)
  · intro u H; have P := (mem_filter.mp H).2; apply mem_filter.mpr;
    refine ⟨mem_range.mpr u.val.val_lt, (ZMod.isUnit_iff_coprime ..).mp (by simp), ?_⟩;
    apply (ZMod.natCast_eq_natCast_iff ..).mp; push_cast; rw [ZMod.natCast_zmod_val];
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun v : (ZMod n)ˣ ↦ v.val) P
  · intro a _ b _ V; exact Units.ext (ZMod.val_injective _ V)
  · intro j J; obtain ⟨h, C, T⟩ := mem_filter.mp J; let u := ZMod.unitOfCoprime j C;
    refine ⟨u, mem_filter.mpr ⟨mem_univ _, Units.ext ?_⟩, ?_⟩
    · have W := (ZMod.natCast_eq_natCast_iff ..).mpr T; simpa [u] using W
    · simp [u, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp h)]

private lemma oddSet (m : ℕ) (C : Nat.Coprime 2 m) :
    m.primeFactors.filter Odd = m.primeFactors := by
  apply filter_eq_self.mpr; intro p P;
  exact
    (Nat.prime_of_mem_primeFactors P).odd_of_ne_two
      (fun H ↦ Nat.prime_two.coprime_iff_not_dvd.mp C (H ▸ Nat.dvd_of_mem_primeFactors P))

private lemma splitTwo (k m : ℕ) (M : 0 < m) (C : Nat.Coprime 2 m) :
    E (2 ^ k * m) = w m * 2 ^ min 2 (k - 1) ∧
      w (2 ^ k * m) = (if k = 0 then 1 else 2) * w m := by
  have I := C.pow_left k; have D := Nat.prime_two.coprime_iff_not_dvd.mp C;
  have Z : 2 ∉ m.primeFactors := fun H ↦ D (Nat.dvd_of_mem_primeFactors H)
  have A : (2 ^ k * m).factorization 2 = k := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) M.ne', Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd D];
    simp
  rw [formula _ (Nat.mul_pos (by positivity) M), A, pow_add]; by_cases K : k = 0
  · subst k; simp [oddN, w, oddSet m C]
  · simp [oddN, w, I.primeFactors_mul, Nat.primeFactors_prime_pow K Nat.prime_two,
        show ¬Odd (2 : ℕ) by decide, filter_insert, oddSet m C, Z, K,
        pow_succ];
      ring

private def dil {R : Type*} [Zero R] (a : ℕ) (f : ℕ → R) (n : ℕ) :=
  if a ∣ n then f (n / a) else 0

private lemma coeff (n : ℕ) (N : 0 < n) :
    (E n : ℤ) = w n - dil 2 (fun t ↦ (w t : ℤ)) n + 2 * dil 4 (fun t ↦ (w t : ℤ)) n := by
  let k := n.factorization 2; let m := n / 2 ^ k;
  have V : 2 ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2;
  have M : 0 < m := Nat.ordCompl_pos 2 N.ne';
  have C : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two N.ne';
  have D : ¬2 ∣ m := Nat.prime_two.coprime_iff_not_dvd.mp C;
  rw [← V, (splitTwo k m M C).1, (splitTwo k m M C).2];
  simp only [Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_ofNat]
  have two (j : ℕ) :
    dil 2 (fun t ↦ (w t : ℤ)) (2 ^ (j + 1) * m) = (if j = 0 then 1 else 2) * (w m : ℤ) := by
    rw [show 2 ^ (j + 1) * m = 2 * (2 ^ j * m) by ring]; simp [dil, (splitTwo j m M C).2]
  have four (j : ℕ) :
    dil 4 (fun t ↦ (w t : ℤ)) (2 ^ (j + 2) * m) = (if j = 0 then 1 else 2) * (w m : ℤ) := by
    rw [show 2 ^ (j + 2) * m = 4 * (2 ^ j * m) by ring]; simp [dil, (splitTwo j m M C).2]
  rcases k with _ | k
  · simp [dil, D, show ¬4 ∣ m from fun H ↦ D ((by decide : 2 ∣ 4).trans H)]
  · rcases k with _ | k
    · rw [two 0]; simp [dil, show ¬4 ∣ 2 * m by omega]; ring
    · rcases k with _ | k
      · rw [two 1, four 0]; norm_num; ring
      · rw [two (k + 2), four (k + 1)]; simp; ring

private lemma dilation {f : ℕ → ℂ} {s z : ℂ} (h : LSeriesHasSum f s z) (a : ℕ) (A : 0 < a) :
    LSeriesHasSum (dil a f) s ((a : ℂ) ^ (-s) * z) := by
  let t := LSeries.term (dil a f) s;
  have V : Function.Injective (fun n : ℕ ↦ a * n) := fun _ _ H ↦ Nat.eq_of_mul_eq_mul_left A H
  have van (n : ℕ) (H : n ∉ Set.range (fun j : ℕ ↦ a * j)) : t n = 0 := by
    have D : ¬a ∣ n := fun ⟨k, K⟩ ↦ H ⟨k, K.symm⟩
    rcases eq_or_ne n 0 with rfl | N
    · simp [t]
    · simp [t, LSeries.term_of_ne_zero N, dil, D]
  apply (V.hasSum_iff van).mp
  apply (h.mul_left ((a : ℂ) ^ (-s))).congr_fun; intro n; rcases eq_or_ne n 0 with rfl | N
  · simp [t]
  · simp [t, LSeries.term_of_ne_zero (mul_ne_zero A.ne' N), LSeries.term_of_ne_zero N, dil,
      Nat.mul_div_cancel_left _ A, Complex.natCast_mul_natCast_cpow, Complex.cpow_neg];
    ring

private lemma series {s : ℂ} (S : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (E n : ℂ)) s
      ((1 - (2 : ℂ) ^ (-s) + 2 * (4 : ℂ) ^ (-s)) * riemannZeta s ^ 2 / riemannZeta (2 * s)) := by
  let f (n : ℕ) : ℂ := w n;
  have H : LSeriesHasSum f s (riemannZeta s ^ 2 / riemannZeta (2 * s)) := by
    simpa [f, w] using LSeriesHasSum_two_pow_omega S
  have U := (H.sub (dilation H 2 (by decide))).add ((dilation H 4 (by decide)).mul_left 2)
  have eq :
    (1 - (2 : ℂ) ^ (-s) + 2 * (4 : ℂ) ^ (-s)) * riemannZeta s ^ 2 / riemannZeta (2 * s) =
      (riemannZeta s ^ 2 / riemannZeta (2 * s) -
          (2 : ℂ) ^ (-s) * (riemannZeta s ^ 2 / riemannZeta (2 * s)) +
        2 * ((4 : ℂ) ^ (-s) * (riemannZeta s ^ 2 / riemannZeta (2 * s)))) :=
    by ring
  rw [eq]; apply U.congr_fun; intro n; rcases eq_or_ne n 0 with rfl | N
  · simp
  · have W := congrArg (fun a : ℤ ↦ (a : ℂ)) (coeff n (Nat.pos_of_ne_zero N));
    change LSeries.term _ _ n = _
    simp only [LSeries.term_of_ne_zero N]; rw [← sub_div, ← mul_div_assoc, ← add_div];
    congr 1; unfold dil at W ⊢; split_ifs at * <;> simpa [f] using W

private abbrev grid (X : ℕ) :=
  ((Icc 1 X) ×ˢ (Icc 1 X)).filter (fun v ↦ v.1 * v.2 ≤ X)

private lemma memGrid (X a b : ℕ) : (a, b) ∈ grid X ↔ 0 < a ∧ 0 < b ∧ a * b ≤ X := by
  simp only [grid, mem_filter, mem_product, mem_Icc]; constructor
  · tauto
  · rintro ⟨A, B, C⟩;
    exact
      ⟨⟨⟨A, (Nat.le_mul_of_pos_right a B).trans C⟩, B, (Nat.le_mul_of_pos_left b A).trans C⟩,
        C⟩

private lemma byProduct (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ v ∈ grid X, f v.1 v.2) = ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f d (n / d) := by
  have H (v : ℕ × ℕ) (V : v ∈ grid X) : v.1 * v.2 ∈ Icc 1 X := by
    obtain ⟨A, B, C⟩ := (memGrid ..).mp V; exact mem_Icc.mpr ⟨Nat.mul_pos A B, C⟩
  rw [← sum_fiberwise_of_maps_to H]; apply sum_congr rfl; intro n N;
  rw [← Nat.sum_divisorsAntidiagonal f]; congr 1; ext ⟨a, b⟩;
  rw [mem_filter, memGrid, Nat.mem_divisorsAntidiagonal]; obtain ⟨A, B⟩ := mem_Icc.mp N;
  constructor
  · rintro ⟨_, V⟩; exact ⟨V, by omega⟩
  · rintro ⟨V, _⟩;
    exact
      ⟨⟨Nat.pos_of_mul_pos_right (V ▸ A), Nat.pos_of_mul_pos_left (V ▸ A), V.trans_le B⟩, V⟩

private noncomputable abbrev D (x : ℝ) :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, (m.divisors.card : ℝ)

private noncomputable abbrev W (x : ℝ) :=
  ∑ m ∈ Icc 1 ⌊x⌋₊, (w m : ℝ)

private lemma tauGrid (X : ℕ) : ((grid X).card : ℝ) = ∑ n ∈ Icc 1 X, (n.divisors.card : ℝ) :=
  by simpa using byProduct X (fun _ _ ↦ 1)

private lemma omegaGrid (X : ℕ) :
    (∑ v ∈ grid X, if v.1.Coprime v.2 then (1 : ℝ) else 0) = ∑ n ∈ Icc 1 X, (w n : ℝ) := by
  rw [byProduct X (fun a b ↦ if a.Coprime b then (1 : ℝ) else 0)]; apply sum_congr rfl;
  intro n N; rw [w, ← card_unitaryDivisors n (Nat.ne_of_gt (mem_Icc.mp N).1)];
  rw [Nat.unitaryDivisors, ← Finset.sum_filter]; simp

private lemma copWeight (a b : ℕ) (A : 0 < a) (B : 0 < b) (X : ℕ) (M : a * b ≤ X) :
    (if a.Coprime b then (1 : ℝ) else 0) =
      ∑ d ∈ Icc 1 X.sqrt, if d ∣ a ∧ d ∣ b then (moebius d : ℝ) else 0 := by
  let g := a.gcd b; have G : g ≠ 0 := (Nat.gcd_pos_of_pos_left b A).ne'
  have F : (Icc 1 X.sqrt).filter (fun d ↦ d ∣ a ∧ d ∣ b) = g.divisors := by
    ext d; simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff, g]; constructor
    · rintro ⟨_, da, db⟩; exact ⟨⟨da, db⟩, G⟩
    · rintro ⟨⟨da, db⟩, _⟩;
      exact
        ⟨⟨Nat.pos_of_dvd_of_pos da A,
            Nat.le_sqrt.mpr
              ((Nat.mul_le_mul (Nat.le_of_dvd A da) (Nat.le_of_dvd B db)).trans M)⟩,
          da, db⟩
  rw [← sum_filter, F];
  have E : ∑ d ∈ g.divisors, moebius d = (1 : ArithmeticFunction ℤ) g := by
    rw [← coe_zeta_mul_apply, coe_zeta_mul_moebius]
  rw [ArithmeticFunction.one_apply] at E; have C := congrArg (fun t : ℤ ↦ (t : ℝ)) E;
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] at C;
  exact C.symm

private lemma scaled (d X : ℕ) (D : 0 < d) :
    ((grid X).filter (fun v ↦ d ∣ v.1 ∧ d ∣ v.2)).card = (grid (X / d ^ 2)).card := by
  symm; apply card_bij (fun v _ ↦ (d * v.1, d * v.2))
  · rintro ⟨a, b⟩ H; obtain ⟨A, B, C⟩ := (memGrid ..).mp H;
    exact
      mem_filter.mpr
        ⟨(memGrid ..).mpr
            ⟨Nat.mul_pos D A, Nat.mul_pos D B, by
              have := Nat.mul_le_of_le_div (d ^ 2) (a * b) X C;
              convert this using 1; ring⟩,
          dvd_mul_right .., dvd_mul_right ..⟩
  · rintro ⟨a, b⟩ _ ⟨c, e⟩ _ H; rw [Prod.mk.injEq] at H;
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left D H.1) (Nat.eq_of_mul_eq_mul_left D H.2)
  · rintro ⟨a, b⟩ H; obtain ⟨M, ⟨i, rfl⟩, ⟨j, rfl⟩⟩ := mem_filter.mp H;
    obtain ⟨A, B, C⟩ := (memGrid ..).mp M;
    refine
      ⟨(i, j), (memGrid ..).mpr ⟨Nat.pos_of_mul_pos_left A, Nat.pos_of_mul_pos_left B, ?_⟩,
        rfl⟩;
    apply (Nat.le_div_iff_mul_le (pow_pos D 2)).mpr; convert C using 1; ring

private lemma squaresSum (x : ℝ) :
    W x = ∑ d ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), (moebius d : ℝ) * D (x / d ^ 2) := by
  let X := ⌊x⌋₊;
  rw [W, ← omegaGrid]; change (∑ v ∈ grid X, _) = _;
  rw [sum_congr rfl
      (fun v h ↦
        copWeight _ _ ((memGrid ..).mp h).1 ((memGrid ..).mp h).2.1 X
          ((memGrid ..).mp h).2.2),
    sum_comm];
  apply sum_congr rfl; intro d H;
  rw [← sum_filter, sum_const, scaled d X (mem_Icc.mp H).1, nsmul_eq_mul, mul_comm]; congr 1;
  rw [tauGrid]; simp only [D, ← Nat.cast_pow, Nat.floor_div_natCast, X]

private noncomputable abbrev mu (d : ℕ) : ℝ :=
  moebius d

private noncomputable abbrev zA :=
  ((riemannZeta 2)⁻¹).re

private noncomputable abbrev zB :=
  (deriv riemannZeta 2 / (riemannZeta 2) ^ 2).re

private noncomputable abbrev c :=
  2 * Real.eulerMascheroniConstant - 1

private noncomputable abbrev mainTerm (y : ℝ) :=
  y * (Real.log y + c)

private lemma moments :
    HasSum (fun d : ℕ ↦ mu d / (d : ℝ) ^ 2) zA ∧
      HasSum (fun d : ℕ ↦ mu d * Real.log d / (d : ℝ) ^ 2) zB := by
  let f (d : ℕ) : ℂ := moebius d
  have eq (s : ℂ) (S : 1 < s.re) : LSeries f s = (riemannZeta s)⁻¹ := by
    have V := LSeries_zeta_mul_Lseries_moebius S; rw [LSeries_zeta_eq_riemannZeta S] at V;
    apply mul_left_cancel₀ (riemannZeta_ne_zero_of_one_lt_re S);
    simpa [f, riemannZeta_ne_zero_of_one_lt_re S] using V
  have V : LSeries f =ᶠ[nhds (2 : ℂ)] riemannZeta⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with
      s S;
    exact eq s S
  have A : LSeries.abscissaOfAbsConv f < (2 : ℂ).re := by
    rw [show LSeries.abscissaOfAbsConv f = 1 from abscissaOfAbsConv_moebius];
    exact_mod_cast (show (1 : ℝ) < (2 : ℂ).re by norm_num)
  have S := (LSeriesSummable_moebius_iff.mpr (by norm_num : 1 < (2 : ℂ).re)).hasSum;
  have T := (LSeriesSummable_logMul_of_lt_re A).hasSum
  have der :=
    (LSeries_hasDerivAt A).unique
      (((differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).hasDerivAt.inv
            (riemannZeta_ne_zero_of_one_lt_re (by norm_num))).congr_of_eventuallyEq
        V)
  have B : LSeries (LSeries.logMul f) 2 = deriv riemannZeta 2 / riemannZeta 2 ^ 2 := by
    linear_combination -der
  change HasSum _ (LSeries f 2) at S; rw [eq 2 (by norm_num)] at S;
  change HasSum _ (LSeries (LSeries.logMul f) 2) at T; rw [B] at T
  constructor
  · apply (Complex.hasSum_re S).congr_fun; intro d; rcases eq_or_ne d 0 with rfl | D
    · simp
    · rw [LSeries.term_of_ne_zero D, Complex.cpow_ofNat];
      have J : (((mu d / (d : ℝ) ^ 2 : ℝ) : ℂ)) = (moebius d : ℂ) / (d : ℂ) ^ 2 := by
        push_cast [mu]; rfl
      rw [← J, Complex.ofReal_re]
  · apply (Complex.hasSum_re T).congr_fun; intro d; rcases eq_or_ne d 0 with rfl | D
    · simp
    · rw [LSeries.term_of_ne_zero D, Complex.cpow_ofNat];
      have J :
        (((mu d * Real.log d / (d : ℝ) ^ 2 : ℝ) : ℂ)) = LSeries.logMul f d / (d : ℂ) ^ 2 := by
        push_cast [mu, LSeries.logMul, f]; ring
      rw [← J, Complex.ofReal_re]

private lemma mainSum (x : ℝ) (X : 0 < x) :
    HasSum (fun d : ℕ ↦ mu d * mainTerm (x / d ^ 2))
      (zA * x * Real.log x + (c * zA - 2 * zB) * x) := by
  obtain ⟨H, J⟩ := moments;
  have T := (H.mul_left (x * (Real.log x + c))).sub (J.mul_left (2 * x));
  rw [show
      zA * x * Real.log x + (c * zA - 2 * zB) * x = x * (Real.log x + c) * zA - 2 * x * zB by
      ring];
  apply T.congr_fun; intro d; rcases eq_or_ne d 0 with rfl | D
  · simp [mainTerm]
  · have P : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr D;
    rw [mainTerm, Real.log_div X.ne' (pow_ne_zero _ P), Real.log_pow]; ring

private lemma pTail (m : ℕ) (M : 0 < m) :
    (∑' i : ℕ, ((i + (m + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 / Real.sqrt m := by
  let f (t : ℝ) := t ^ (-(3 / 2 : ℝ)); have P : 0 < (m : ℝ) := by exact_mod_cast M
  have A : AntitoneOn f (Set.Ici (m : ℝ)) := fun a ha b _ H ↦
    Real.rpow_le_rpow_of_nonpos (P.trans_le ha) H (by norm_num)
  have T :=
    A.tsum_comp_add_le_integral m (integrableOn_Ioi_rpow_of_lt (by norm_num) P)
      (fun t h ↦ Real.rpow_nonneg (P.le.trans (le_of_lt h)) _)
  rw [integral_Ioi_rpow_of_lt (by norm_num) P] at T;
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg P.le, ←
    Real.sqrt_eq_rpow] at T;
  apply le_trans (by simpa only [f, Nat.add_assoc] using T); ring_nf; exact le_rfl

private lemma absMu (d : ℕ) : |mu d| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := d))

private lemma tailTerm (x : ℝ) (m d : ℕ) (M : 0 < m) (Hx : 0 < x) (Y : (m : ℝ) ≤ √x)
    (L : √x ≤ d) :
    |mu d * mainTerm (x / d ^ 2)| ≤ (4 + |c|) * x / (√(m : ℝ)) * ((d : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have Ym := Real.sqrt_pos.mpr Hx; have P : 0 < (m : ℝ) := by exact_mod_cast M
  have D : 0 < (d : ℝ) := Ym.trans_le L;
  have G : 0 ≤ Real.log ((d : ℝ) / √x) := Real.log_nonneg ((one_le_div Ym).mpr L)
  have J := Real.log_le_rpow_div (div_nonneg D.le Ym.le) (by norm_num : 0 < (1 / 2 : ℝ));
  rw [← Real.sqrt_eq_rpow] at J
  have S : Real.sqrt ((d : ℝ) / √x) ≤ Real.sqrt ((d : ℝ) / m) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left D.le P Y)
  have U : 1 ≤ Real.sqrt ((d : ℝ) / m) :=
    Real.one_le_sqrt.mpr ((one_le_div P).mpr (Y.trans L))
  have logeq : Real.log (x / (d : ℝ) ^ 2) = -2 * Real.log ((d : ℝ) / √x) := by
    rw [Real.log_div Hx.ne' (pow_ne_zero _ D.ne'), Real.log_pow, Real.log_div D.ne' Ym.ne',
      Real.log_sqrt Hx.le];
    ring
  have G' : |Real.log (x / (d : ℝ) ^ 2) + c| ≤ (4 + |c|) * Real.sqrt ((d : ℝ) / m) := by
    rw [logeq]; apply (abs_add_le ..).trans;
    rw [abs_mul, abs_of_nonneg G, show |(-2 : ℝ)| = 2 by norm_num];
    nlinarith [mul_nonneg (abs_nonneg c) (sub_nonneg.mpr U)]
  have R : (d : ℝ) ^ (-(3 / 2 : ℝ)) = Real.sqrt d / (d : ℝ) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_sub D]; norm_num
  unfold mainTerm; rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg Hx.le (sq_nonneg _)), R];
  calc
    _ ≤ 1 * ((x / (d : ℝ) ^ 2) * ((4 + |c|) * Real.sqrt ((d : ℝ) / m))) :=
      mul_le_mul (absMu _) (mul_le_mul_of_nonneg_left G' (by positivity)) (by positivity)
        (by norm_num)
    _ = _ := by rw [Real.sqrt_div D.le]; ring

private lemma rootFloor (x : ℝ) (X : 1 ≤ x) :
    let m := Nat.sqrt ⌊x⌋₊;
    1 ≤ m ∧ (m : ℝ) ≤ √x ∧ √x < (m : ℝ) + 1 := by
  intro m; have Q : 0 ≤ x := by linarith
  have T := Nat.sqrt_le ⌊x⌋₊; have U := Nat.lt_succ_sqrt ⌊x⌋₊; have L := Nat.floor_le Q;
  have G := Nat.lt_floor_add_one x;
  refine ⟨Nat.le_sqrt.mpr (Nat.le_floor (by simpa using X)), Real.le_sqrt_of_sq_le ?_, ?_⟩
  · exact
      le_trans
        (by exact_mod_cast (show m ^ 2 ≤ ⌊x⌋₊ from by simpa [pow_two, m] using T) :
          (m : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ))
        L
  · have H : (⌊x⌋₊ : ℝ) + 1 ≤ (m + 1 : ℝ) ^ 2 := by
      exact_mod_cast (show ⌊x⌋₊ + 1 ≤ (m + 1) ^ 2 from by simpa [pow_two] using U)
    nlinarith [Real.sq_sqrt Q, Real.sqrt_nonneg x, Nat.cast_nonneg (α := ℝ) m]

private lemma Werror :
    ∃ K : ℝ,
      0 ≤ K ∧
        ∀ x : ℝ,
          1 ≤ x →
            |W x - (zA * x * Real.log x + (c * zA - 2 * zB) * x)| ≤
              K * √x * (1 + Real.log x) := by
  obtain ⟨C, cert⟩ := divisor_summatory_asymptotic; let C' := max 0 C; let B := 4 + |c|;
  use C' + 8 * B; constructor
  · dsimp [C', B]; positivity
  · intro x X; have Xp : 0 < x := by linarith
    let m := Nat.sqrt ⌊x⌋₊; obtain ⟨M, Y, L⟩ := rootFloor x X; change 1 ≤ m at M;
    change (m : ℝ) ≤ √x at Y; change √x < (m : ℝ) + 1 at L;
    have P : 0 < (m : ℝ) := by exact_mod_cast M
    have Q := Real.sqrt_pos.mpr Xp; have Lx := Real.log_nonneg X
    let h (d : ℕ) := mu d * mainTerm (x / d ^ 2); have F := mainSum x Xp;
    have E := F.summable.sum_add_tsum_nat_add (m + 1); rw [F.tsum_eq] at E
    have split : ∑ d ∈ range (m + 1), h d = ∑ d ∈ Icc 1 m, h d := by
      have seteq : range (m + 1) = insert 0 (Icc 1 m) := by ext d; simp; omega
      rw [seteq, sum_insert (by simp)]; simp [h, mainTerm]
    change (∑ d ∈ range (m + 1), h d) + (∑' i : ℕ, h (i + (m + 1))) = _ at E; rw [split] at E
    have K : (∑ d ∈ Icc 1 m, (d : ℝ)⁻¹) ≤ 1 + Real.log x := by
      have T := harmonic_le_one_add_log m; rw [harmonic_eq_sum_Icc, Rat.cast_sum] at T;
      simp only [Rat.cast_inv, Rat.cast_natCast] at T; apply T.trans; apply add_le_add_right;
      apply Real.log_le_log P; have T := Real.sq_sqrt Xp.le;
      nlinarith [Y, show 1 ≤ √x from Real.one_le_sqrt.mpr X]
    have finitePart : |W x - ∑ d ∈ Icc 1 m, h d| ≤ C' * √x * (1 + Real.log x) := by
      rw [squaresSum, ← sum_sub_distrib]; apply (abs_sum_le_sum_abs _ _).trans;
      calc
        _ ≤ ∑ d ∈ Icc 1 m, C' * √x * (d : ℝ)⁻¹ := by
          apply sum_le_sum; intro d hd; obtain ⟨A, Z⟩ := mem_Icc.mp hd;
          have dp : 0 < (d : ℝ) := by exact_mod_cast A
          have dy : (d : ℝ) ≤ √x := (show (d : ℝ) ≤ m from by exact_mod_cast Z).trans Y
          have xx : 1 ≤ x / (d : ℝ) ^ 2 :=
            (one_le_div (sq_pos_of_pos dp)).mpr
              (by nlinarith [Real.sq_sqrt Xp.le, mul_self_le_mul_self dp.le dy]);
          have J := cert _ xx
          have J' : |D (x / d ^ 2) - mainTerm (x / d ^ 2)| ≤ C' * (√x / (d : ℝ)) := by
            rw [show √x / (d : ℝ) = √(x / (d : ℝ) ^ 2) by
                rw [Real.sqrt_div Xp.le, Real.sqrt_sq dp.le]];
            apply
              le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.sqrt_nonneg _));
            simpa only [D, mainTerm, c, mul_add, mul_comm] using J
          dsimp only [h]; rw [← mul_sub, abs_mul];
          have Z := mul_le_mul (absMu d) J' (abs_nonneg _) (by norm_num);
          convert Z using 1; ring
        _ ≤ _ := by
          rw [← mul_sum];
          exact mul_le_mul_of_nonneg_left K (mul_nonneg (le_max_left ..) Q.le)
    let g (i : ℕ) := ((i + (m + 1) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ));
    have Sg : Summable g :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
        (add_left_injective (m + 1));
    have G := pTail m M
    have tail : |∑' i : ℕ, h (i + (m + 1))| ≤ 8 * B * √x := by
      have A :=
        tsum_of_norm_bounded (Sg.hasSum.mul_left (B * x / √(m : ℝ)))
          (fun i ↦ by
            rw [Real.norm_eq_abs];
            exact
              tailTerm x m _ M Xp Y (by push_cast; linarith : √x ≤ ((i + (m + 1) : ℕ) : ℝ)))
      rw [Real.norm_eq_abs] at A; apply A.trans;
      apply (mul_le_mul_of_nonneg_left G (by dsimp [B]; positivity)).trans
      have sq := Real.sq_sqrt P.le;
      have H2 : x ≤ 2 * (m : ℝ) * √x := by
        nlinarith [Real.sq_sqrt Xp.le,
          mul_le_mul_of_nonneg_right
            (show √x ≤ 2 * (m : ℝ) from by
              linarith [show (1 : ℝ) ≤ m from by exact_mod_cast M])
            Q.le]
      change B * x / √(m : ℝ) * (2 / √(m : ℝ)) ≤ _; field_simp [Real.sqrt_pos.mpr P]; rw [sq];
      have Hb : 0 ≤ B := by dsimp [B]; positivity
      nlinarith [mul_le_mul_of_nonneg_left H2 Hb, mul_nonneg (mul_nonneg Hb P.le) Q.le]
    rw [← E, sub_add_eq_sub_sub]; apply (abs_sub ..).trans;
    nlinarith [tail, finitePart,
      mul_nonneg (mul_nonneg (show 0 ≤ 8 * B by dsimp [B]; positivity) Q.le) Lx]

private noncomputable abbrev Esum (x : ℝ) :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (E n : ℝ)

private lemma sumDil (X d : ℕ) (P : 0 < d) (f : ℕ → ℝ) :
    (∑ n ∈ Icc 1 X, dil d f n) = ∑ n ∈ Icc 1 (X / d), f n := by
  unfold dil; rw [← sum_filter]; symm; apply sum_bij (fun n _ ↦ d * n)
  · intro n h; obtain ⟨A, B⟩ := mem_Icc.mp h;
    exact
      mem_filter.mpr
        ⟨mem_Icc.mpr
            ⟨Nat.mul_pos P A, by simpa only [mul_comm] using (Nat.le_div_iff_mul_le P).mp B⟩,
          dvd_mul_right ..⟩
  · intro a _ b _ E; exact Nat.eq_of_mul_eq_mul_left P E
  · intro n N; obtain ⟨h, ⟨k, rfl⟩⟩ := mem_filter.mp N; obtain ⟨A, B⟩ := mem_Icc.mp h;
    exact
      ⟨k,
        mem_Icc.mpr
          ⟨Nat.pos_of_mul_pos_left A,
            (Nat.le_div_iff_mul_le P).mpr (by simpa only [mul_comm] using B)⟩,
        rfl⟩
  · intro n _; rw [Nat.mul_div_cancel_left _ P]

private lemma dyadicSum (x : ℝ) : Esum x = W x - W (x / 2) + 2 * W (x / 4) := by
  have eq (n : ℕ) (N : n ∈ Icc 1 ⌊x⌋₊) :
    (E n : ℝ) = (w n : ℝ) - dil 2 (fun j ↦ (w j : ℝ)) n + 2 * dil 4 (fun j ↦ (w j : ℝ)) n :=
    by
    have C := congrArg (fun j : ℤ ↦ (j : ℝ)) (coeff n (mem_Icc.mp N).1); unfold dil at C ⊢;
    split_ifs at * <;>
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
        Int.cast_zero] using C
  rw [Esum, sum_congr rfl eq, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    sumDil _ 2 (by decide), sumDil _ 4 (by decide)];
  simp only [W, ← Nat.floor_div_natCast, Nat.cast_ofNat]

private noncomputable abbrev K0 :=
  c * zA - 2 * zB

private noncomputable abbrev K1 :=
  K0 - zA * Real.log 2 / 2

private noncomputable abbrev leading (x : ℝ) :=
  zA * x * Real.log x + K0 * x

private lemma asymp :
    ∃ M : ℝ,
      ∀ x : ℝ,
        4 ≤ x → |Esum x - (zA * x * Real.log x + K1 * x)| ≤ M * √x * Real.log (2 * x) := by
  obtain ⟨K, Kpos, H⟩ := Werror; let L := Real.log 2;
  have Lpos : 0 < L := Real.log_pos (by norm_num); use 4 * K * (1 + L⁻¹); intro x X;
  have Xp : 0 < x := by linarith
  have bound (d : ℝ) (D : 1 ≤ d) (S : d ≤ x) :
    |W (x / d) - leading (x / d)| ≤ K * √x * (1 + Real.log x) := by
    have P : 0 < d := by linarith
    have A : 1 ≤ x / d := (one_le_div P).mpr S; have B : x / d ≤ x := div_le_self Xp.le D;
    exact
      (H _ A).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt B) Kpos)
          (by linarith [Real.log_le_log (by linarith : 0 < x / d) B])
          (by linarith [Real.log_nonneg A]) (by positivity))
  have A : |W x - leading x| ≤ _ := H x (by linarith);
  have B := bound 2 (by norm_num) (by linarith); have D := bound 4 (by norm_num) X
  have eq :
    leading x - leading (x / 2) + 2 * leading (x / 4) = zA * x * Real.log x + K1 * x := by
    have T : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    simp only [leading, K1, Real.log_div Xp.ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div Xp.ne' (by norm_num : (4 : ℝ) ≠ 0), T];
    ring
  rw [dyadicSum, ← eq,
    show
      W x - W (x / 2) + 2 * W (x / 4) - (leading x - leading (x / 2) + 2 * leading (x / 4)) =
        ((W x - leading x) - (W (x / 2) - leading (x / 2))) +
          2 * (W (x / 4) - leading (x / 4))
      by ring]
  have absBound :=
    abs_add_le ((W x - leading x) - (W (x / 2) - leading (x / 2)))
      (2 * (W (x / 4) - leading (x / 4)));
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at absBound;
  have diffBound := abs_sub (W x - leading x) (W (x / 2) - leading (x / 2));
  have first :
    |(W x - leading x) - (W (x / 2) - leading (x / 2)) + 2 * (W (x / 4) - leading (x / 4))| ≤
      4 * K * √x * (1 + Real.log x) :=
    by linarith
  apply first.trans; rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Xp.ne'];
  have logx := Real.log_nonneg (by linarith : 1 ≤ x);
  have hh : 1 + Real.log x ≤ (1 + L⁻¹) * (L + Real.log x) := by
    field_simp [Lpos];
    nlinarith [sq_nonneg L]
  convert mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4 * K * √x) using 1; ring

end EuclideanProgressionMean
open EuclideanProgressionMean
/-- **The two-term mean of admissible Euclidean progression classes.**

For $m\ge1$, let $E(m)$ count the units modulo $m$ whose square is one. Its Dirichlet series
for real $s>1$ is $(1-2^{-s}+2\cdot4^{-s})\zeta(s)^2/\zeta(2s)$. The sum through $X$ is
$X\log X/\zeta(2)+CX+O(\sqrt X\log(2X))$, where
$C=(2\gamma-1-2\zeta'(2)/\zeta(2)-(\log2)/2)/\zeta(2)$. The correction at two matters
for the linear term. Square-divisor Möbius inversion reduces the sum to the divisor problem.

Source: Keith Conrad, [*Euclidean Proofs of Dirichlet’s Theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dirichleteuclid.pdf#page=1),
Theorems 1–2, p. 1, and the modulus 24 discussion, p. 2, identify the Euclidean classes.
The Dirichlet series and summatory estimates are derived here. -/
public theorem two_term_average_of_euclidean_progression_classes :
    let count (n : ℕ) := Nat.card { u : (ZMod n)ˣ // u ^ 2 = 1 }
    let A := ((riemannZeta 2)⁻¹).re
    let C :=
      (2 * Real.eulerMascheroniConstant - 1) * A -
          2 * (deriv riemannZeta 2 / (riemannZeta 2) ^ 2).re -
        A * Real.log 2 / 2
    (∀ s : ℝ,
        1 < s →
          LSeriesHasSum (fun n ↦ (count n : ℂ)) (s : ℂ)
            ((1 - (2 : ℂ) ^ (-(s : ℂ)) + 2 * (4 : ℂ) ^ (-(s : ℂ))) * riemannZeta s ^ 2 /
              riemannZeta (2 * s))) ∧
      (∃ M : ℝ,
          ∀ x : ℝ,
            4 ≤ x →
              |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (count n : ℝ)) - (A * x * Real.log x + C * x)| ≤
                M * Real.sqrt x * Real.log (2 * x)) ∧
        (∑ n ∈ Finset.Icc 1 1000, count n) = 4776 := by
  intro count A C; constructor
  · intro s S;
    apply
      (LSeriesHasSum_congr _ _ (f := fun n ↦ (E n : ℂ))
          (fun {n} N ↦ by
            exact congrArg (fun j : ℕ ↦ (j : ℂ)) (cardU n (Nat.pos_of_ne_zero N)).symm)).mp;
    exact series S
  · constructor
    · obtain ⟨M, H⟩ := asymp; use M; intro x X;
      rw [Finset.sum_congr rfl
          (fun n h ↦ congrArg (fun j : ℕ ↦ (j : ℝ)) (cardU n (Finset.mem_Icc.mp h).1))];
      exact H _ X
    · rw [Finset.sum_congr rfl
          (fun n h ↦
            (cardU n (Finset.mem_Icc.mp h).1).trans (formula n (Finset.mem_Icc.mp h).1))];
      decide +kernel

end MetaMathlibExt
