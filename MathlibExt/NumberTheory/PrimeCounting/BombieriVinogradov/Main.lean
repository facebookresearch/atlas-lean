/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SiegelWalfisz.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.KeyEstimate
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.ReductionCharacters
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.ReductionDyadic
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.ReductionPrimitive
import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov.TotientReciprocal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-!
# The Bombieri–Vinogradov theorem from the Siegel–Walfisz theorem

The Bombieri–Vinogradov sum is reduced, through Dirichlet characters, to the prime number theorem
with a power-of-logarithm error (for the principal characters), to the Siegel–Walfisz theorem (for
primitive characters of small conductor) and to the maximal large-sieve estimate
`primitive_psi_maximal` (for primitive characters of large conductor, summed dyadically).

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Springer, 2000, Chapter 28.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov

open ArithmeticFunction Finset Filter MetaMathlibExt.NumberTheory.PrimeCounting
open MathlibExt.NumberTheory.SiegelWalfisz

private theorem unbotD_max_image_le {ι : Type*} {_ : DecidableEq ℝ} (s : Finset ι) (f : ι → ℝ)
    {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, f i ≤ B) : (s.image f).max.unbotD 0 ≤ B := by
  induction hmax : (s.image f).max using WithBot.recBotCoe with
  | bot => simpa using hB
  | coe m =>
    have hm : m ∈ s.image f := Finset.mem_of_max hmax
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    simpa using h i hi

/-- The maximum over `y ≤ x` of `|ψ(y) - y|`. -/
private noncomputable def piErr (x : ℕ) : ℝ :=
  (range (x + 1)).sup' nonempty_range_add_one
    (fun y => ‖(∑ n ∈ Ioc 0 y, (1 : ℂ) * (Λ n : ℂ)) - (y : ℂ)‖)

/-- The maximum over `y ≤ x` of `|ψ(y, χ)|` for a character `χ` of some modulus. -/
private noncomputable def charMax (x : ℕ) (s : Σ d, DirichletCharacter ℂ d) : ℝ :=
  (range (x + 1)).sup' nonempty_range_add_one
    (fun y => ‖∑ n ∈ Ioc (0 : ℕ) y, s.2 (n : ZMod s.1) * (Λ n : ℂ)‖)

private theorem charMax_nonneg (x : ℕ) (s : Σ d, DirichletCharacter ℂ d) : 0 ≤ charMax x s :=
  (norm_nonneg _).trans (le_sup' (fun y => ‖∑ n ∈ Ioc (0 : ℕ) y, s.2 (n : ZMod s.1) * (Λ n : ℂ)‖)
    (mem_range.mpr (Nat.succ_pos x)))

private theorem piErr_nonneg (x : ℕ) : 0 ≤ piErr x :=
  (norm_nonneg _).trans (le_sup' (fun y => ‖(∑ n ∈ Ioc 0 y, (1 : ℂ) * (Λ n : ℂ)) - (y : ℂ)‖)
    (mem_range.mpr (Nat.succ_pos x)))

private theorem le_charMax (x : ℕ) (s : Σ d, DirichletCharacter ℂ d) {y : ℕ}
    (hy : y ∈ range (x + 1)) :
    ‖∑ n ∈ Ioc (0 : ℕ) y, s.2 (n : ZMod s.1) * (Λ n : ℂ)‖ ≤ charMax x s :=
  le_sup' (fun y => ‖∑ n ∈ Ioc (0 : ℕ) y, s.2 (n : ZMod s.1) * (Λ n : ℂ)‖) hy

private theorem le_piErr (x : ℕ) {y : ℕ} (hy : y ∈ range (x + 1)) :
    ‖(∑ n ∈ Ioc 0 y, (1 : ℂ) * (Λ n : ℂ)) - (y : ℂ)‖ ≤ piErr x :=
  le_sup' (fun y => ‖(∑ n ∈ Ioc 0 y, (1 : ℂ) * (Λ n : ℂ)) - (y : ℂ)‖) hy

open Classical in
private theorem card_ne_one_add_one_le (q : ℕ) [NeZero q] :
    ((univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) + 1 ≤ q.totient := by
  classical
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [Finset.filter_ne' univ (1 : DirichletCharacter ℂ q), Finset.card_erase_of_mem (mem_univ _),
    card_univ, hcard]
  have : 1 ≤ q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h : ((q.totient - 1 : ℕ) : ℝ) = q.totient - 1 := by push_cast [Nat.cast_sub this]; ring
  rw [h]; linarith

open Classical in
private theorem maxUpToError_le (x q : ℕ) [NeZero q] (hx : 1 ≤ x) :
    bombieriVinogradovMaxUpToError x q ≤
      (1 / (q.totient : ℝ)) * (piErr x +
        ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        charMax x ⟨χ.conductor, χ.primitiveCharacter⟩) + q * Real.log x := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have hBd0 : 0 ≤ (1 / (q.totient : ℝ)) * (piErr x + ∑ χ ∈ univ.filter
      (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        charMax x ⟨χ.conductor, χ.primitiveCharacter⟩) + q * Real.log x := by
    have := piErr_nonneg x
    have : 0 ≤ ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        charMax x ⟨χ.conductor, χ.primitiveCharacter⟩ :=
      sum_nonneg fun χ _ => charMax_nonneg x _
    positivity
  unfold bombieriVinogradovMaxUpToError
  refine unbotD_max_image_le (range (x + 1))
    (fun y => bombieriVinogradovMaxResidueError y q) hBd0 ?_
  intro y hy
  have hyx : y ≤ x := Nat.lt_succ_iff.mp (mem_range.mp hy)
  unfold bombieriVinogradovMaxResidueError
  refine unbotD_max_image_le _
    (fun a => bombieriVinogradovResidueError y q a) hBd0 ?_
  intro a ha
  have hac : a.Coprime q := (mem_filter.mp ha).2
  -- the error from non-coprime prime powers
  set Bq := ∑ n ∈ (Ioc 0 y).filter (fun n => ¬ n.Coprime q), Λ n with hBq
  have hBq : Bq ≤ q * Real.log x := by
    have hlogy : Real.log y ≤ Real.log x := by
      rcases Nat.eq_zero_or_pos y with rfl | hy0
      · simpa using hlogx
      · exact Real.log_le_log (by exact_mod_cast hy0) (by exact_mod_cast hyx)
    exact (sum_vonMangoldt_not_coprime_le (NeZero.ne q) y).trans
      (mul_le_mul_of_nonneg_left hlogy (by positivity))
  have h1 : ‖(∑ n ∈ Ioc 0 y, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) - (y : ℂ)‖ ≤
      piErr x + q * Real.log x := by
    calc _ = ‖((∑ n ∈ Ioc 0 y, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) -
            ∑ n ∈ Ioc 0 y, (1 : ℂ) * (Λ n : ℂ)) +
          ((∑ n ∈ Ioc 0 y, (1 : ℂ) * (Λ n : ℂ)) - (y : ℂ))‖ := by ring_nf
      _ ≤ Bq + piErr x := (norm_add_le _ _).trans (add_le_add (norm_psi_one_sub_le q y)
          (le_piErr x hy))
      _ ≤ piErr x + q * Real.log x := by linarith
  have h2 : ∀ χ : DirichletCharacter ℂ q, ‖∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)‖ ≤
      charMax x ⟨χ.conductor, χ.primitiveCharacter⟩ + q * Real.log x := by
    intro χ
    calc _ = ‖(∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ) - ∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n : ℂ)) +
          ∑ n ∈ Ioc 0 y, χ.primitiveCharacter n * (Λ n : ℂ)‖ := by ring_nf
      _ ≤ Bq + charMax x ⟨χ.conductor, χ.primitiveCharacter⟩ :=
          (norm_add_le _ _).trans (add_le_add (norm_psi_sub_primitive_le χ y)
            (le_charMax x ⟨χ.conductor, χ.primitiveCharacter⟩ hy))
      _ ≤ _ := by linarith
  calc bombieriVinogradovResidueError y q a
      ≤ ((q.totient : ℝ))⁻¹ *
        (‖(∑ n ∈ Ioc 0 y, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) - (y : ℂ)‖ +
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ‖∑ n ∈ Ioc 0 y, χ n * (Λ n : ℂ)‖) := by
        convert residueError_le hac y using 3
    _ ≤ ((q.totient : ℝ))⁻¹ * ((piErr x + q * Real.log x) +
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            (charMax x ⟨χ.conductor, χ.primitiveCharacter⟩ + q * Real.log x)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h1 (sum_le_sum fun χ _ => h2 χ)) ?_
        positivity
    _ = (1 / (q.totient : ℝ)) * (piErr x +
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            charMax x ⟨χ.conductor, χ.primitiveCharacter⟩) +
          (1 / (q.totient : ℝ)) *
            (((univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card + 1) *
              (q * Real.log x)) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
        refine add_le_add (le_refl _) ?_
        have hc := card_ne_one_add_one_le q
        have hql : 0 ≤ (q : ℝ) * Real.log x := by positivity
        rw [← mul_assoc, one_div_mul_eq_div]
        calc (((univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) + 1) /
              q.totient * (q * Real.log x)
            ≤ 1 * (q * Real.log x) := by
              gcongr
              rw [div_le_one hφ]; exact hc
          _ = q * Real.log x := one_mul _

open Classical in
private theorem bvSum_le (x : ℕ) (A : ℝ) (hx : 1 ≤ x)
    (hQx : ⌊Real.sqrt x / Real.log x ^ (A + 5)⌋₊ ≤ x) :
    bombieriVinogradovSum x A ≤
      (∑ k ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ (A + 5)⌋₊, (1 : ℝ) / k.totient) * piErr x +
      (∑ k ∈ Icc 1 ⌊Real.sqrt x / Real.log x ^ (A + 5)⌋₊, (1 : ℝ) / k.totient) *
        ∑ d ∈ Icc 2 ⌊Real.sqrt x / Real.log x ^ (A + 5)⌋₊, (1 : ℝ) / d.totient *
          ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
            charMax x ⟨d, ψ⟩ +
      (⌊Real.sqrt x / Real.log x ^ (A + 5)⌋₊ : ℝ) ^ 2 * Real.log x := by
  set Q := ⌊Real.sqrt x / Real.log x ^ (A + 5)⌋₊ with hQ
  have hr0 : 0 ≤ Real.sqrt x / Real.log x ^ (A + 5) := by
    have : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
    positivity
  have hsum : bombieriVinogradovSum x A = ∑ q ∈ Icc 1 Q, bombieriVinogradovMaxUpToError x q := by
    unfold bombieriVinogradovSum
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [mem_filter, mem_range, mem_Icc, hQ]
    constructor
    · rintro ⟨_, hq0, hqr⟩
      exact ⟨hq0, Nat.le_floor hqr⟩
    · rintro ⟨hq1, hqQ⟩
      exact ⟨by omega, hq1, (Nat.le_floor_iff hr0).mp hqQ⟩
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  rw [hsum]
  calc ∑ q ∈ Icc 1 Q, bombieriVinogradovMaxUpToError x q
      ≤ ∑ q ∈ Icc 1 Q, ((1 / (q.totient : ℝ)) * piErr x +
          (1 / (q.totient : ℝ)) * ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            charMax x ⟨χ.conductor, χ.primitiveCharacter⟩ + Q * Real.log x) := by
        refine sum_le_sum fun q hq => ?_
        have hq1 := (mem_Icc.mp hq).1
        have hqQ := (mem_Icc.mp hq).2
        have : NeZero q := ⟨by omega⟩
        have h := maxUpToError_le x q hx
        have hqQ' : (q : ℝ) * Real.log x ≤ Q * Real.log x := by
          gcongr
        rw [mul_add] at h
        refine le_of_le_of_eq (h.trans (add_le_add (le_refl _) hqQ')) ?_
        congr!
    _ = (∑ k ∈ Icc 1 Q, (1 : ℝ) / k.totient) * piErr x +
        ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) *
          ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            charMax x ⟨χ.conductor, χ.primitiveCharacter⟩ +
        (Q : ℝ) * (Q * Real.log x) := by
        rw [sum_add_distrib, sum_add_distrib, sum_mul, sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp
    _ ≤ _ := by
        have h := sum_moduli_le_sum_primitive Q (charMax x) (charMax_nonneg x)
        have : (Q : ℝ) * (Q * Real.log x) = (Q : ℝ) ^ 2 * Real.log x := by ring
        rw [this]
        gcongr

private theorem sum_range_succ_eq_sum_Ioc (f : ℕ → ℂ) (hf : f 0 = 0) (y : ℕ) :
    ∑ n ∈ range (y + 1), f n = ∑ n ∈ Ioc 0 y, f n := by
  have : Ioc 0 y = (range (y + 1)).erase 0 := by
    ext n; simp only [mem_Ioc, mem_erase, mem_range]; omega
  rw [this, sum_erase _ hf]

private theorem log_half_pos {x : ℕ} (hx : 3 ≤ x) : 0 < Real.log x / 2 := by
  have : 1 < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have := Real.log_pos this; positivity

private theorem log_ge_half {x y : ℕ} (hx : 3 ≤ x) (hy : Real.sqrt x ≤ y) :
    Real.log x / 2 ≤ Real.log y := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  calc Real.log x / 2 = Real.log (Real.sqrt x) := by
        rw [Real.log_sqrt hx0.le]
    _ ≤ Real.log y := Real.log_le_log hs hy

/-- A saving `y / (log y)^A` at `√x ≤ y ≤ x` gives `2^A x / (log x)^A`. -/
private theorem div_log_rpow_le {x y : ℕ} {A C : ℝ} (hA : 0 < A) (hC : 0 < C) (hx : 3 ≤ x)
    (hy : Real.sqrt x ≤ y) (hyx : y ≤ x) :
    C * y / Real.log y ^ A ≤ C * 2 ^ A * x / Real.log x ^ A := by
  have hL := log_half_pos hx
  have hly := log_ge_half hx hy
  have hLA : 0 < (Real.log x / 2) ^ A := Real.rpow_pos_of_pos hL A
  have hlyA : (Real.log x / 2) ^ A ≤ Real.log y ^ A := Real.rpow_le_rpow hL.le hly hA.le
  have hdiv : (Real.log x / 2) ^ A = Real.log x ^ A / 2 ^ A :=
    Real.div_rpow (by linarith) (by norm_num) A
  have h2A : (0 : ℝ) < 2 ^ A := Real.rpow_pos_of_pos (by norm_num) A
  calc C * y / Real.log y ^ A ≤ C * x / (Real.log x / 2) ^ A := by
        gcongr
    _ = C * 2 ^ A * x / Real.log x ^ A := by
        rw [hdiv]; field_simp

private theorem piErr_le (x : ℕ) {A C X₀ : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hP : ∀ y : ℝ, X₀ ≤ y →
      |∑ n ∈ Finset.range (⌊y⌋₊ + 1), ArithmeticFunction.vonMangoldt n - y| ≤
        C * y / Real.log y ^ A)
    (hx : X₀ ≤ Real.sqrt x) (hx3 : 3 ≤ x) :
    piErr x ≤ C * 2 ^ A * x / Real.log x ^ A + 8 * Real.sqrt x := by
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hmain0 : 0 ≤ C * 2 ^ A * x / Real.log x ^ A := by
    have := log_half_pos hx3
    have : 0 ≤ Real.log x := by linarith
    positivity
  refine Finset.sup'_le _ _ fun y hy => ?_
  have hyx : y ≤ x := Nat.lt_succ_iff.mp (mem_range.mp hy)
  have hre : ‖(∑ n ∈ Ioc 0 y, (1 : ℂ) * (Λ n : ℂ)) - (y : ℂ)‖ =
      |∑ n ∈ Ioc 0 y, Λ n - y| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; simp
  rw [hre]
  by_cases hys : Real.sqrt x ≤ y
  · have h := hP y (hx.trans hys)
    rw [Nat.floor_natCast] at h
    have hsum : ∑ n ∈ Finset.range (y + 1), Λ n = ∑ n ∈ Ioc 0 y, Λ n := by
      have := sum_range_succ_eq_sum_Ioc (fun n => (Λ n : ℂ)) (by simp) y
      exact_mod_cast this
    rw [hsum] at h
    exact h.trans ((div_log_rpow_le hA hC hx3 hys hyx).trans
      (le_add_of_nonneg_right (by positivity)))
  · push Not at hys
    have h7 : ∑ n ∈ Ioc 0 y, Λ n ≤ 7 * y := by
      have h := Chebyshev.psi_le_const_mul_self (x := (y : ℝ)) (Nat.cast_nonneg y)
      simp only [Chebyshev.psi, Nat.floor_natCast] at h
      have hl : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [Nat.cast_nonneg (α := ℝ) y]
    have h0 : 0 ≤ ∑ n ∈ Ioc 0 y, Λ n := sum_nonneg fun _ _ => vonMangoldt_nonneg
    have : |∑ n ∈ Ioc 0 y, Λ n - y| ≤ 8 * Real.sqrt x := by
      rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) y]
    linarith

private theorem charMax_le_of_small (x d : ℕ) (ψ : DirichletCharacter ℂ d) (hd2 : 2 ≤ d)
    (hψ : ψ.IsPrimitive) {A B C X₀ : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hS : ∀ y : ℝ, X₀ ≤ y → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 ≤ q →
      (q : ℝ) ≤ Real.log y ^ B → χ ≠ 1 →
        ‖∑ n ∈ Finset.range (⌊y⌋₊ + 1), χ n * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
          C * y / Real.log y ^ A)
    (hB : 0 < B) (hx : X₀ ≤ Real.sqrt x) (hx3 : 3 ≤ x) (hdB : (d : ℝ) ≤ (Real.log x / 2) ^ B) :
    charMax x ⟨d, ψ⟩ ≤ C * 2 ^ A * x / Real.log x ^ A + 8 * Real.sqrt x := by
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hmain0 : 0 ≤ C * 2 ^ A * x / Real.log x ^ A := by
    have := log_half_pos hx3
    have : 0 ≤ Real.log x := by linarith
    positivity
  have hne : ψ ≠ 1 := by
    rintro rfl
    have : NeZero d := ⟨by omega⟩
    have h1 := DirichletCharacter.conductor_one (R := ℂ) (n := d)
    rw [DirichletCharacter.IsPrimitive, h1] at hψ
    omega
  refine Finset.sup'_le _ _ fun y hy => ?_
  have hyx : y ≤ x := Nat.lt_succ_iff.mp (mem_range.mp hy)
  change ‖∑ n ∈ Ioc (0 : ℕ) y, ψ (n : ZMod d) * (Λ n : ℂ)‖ ≤ _
  by_cases hys : Real.sqrt x ≤ y
  · have hdy : (d : ℝ) ≤ Real.log y ^ B :=
      hdB.trans (Real.rpow_le_rpow (log_half_pos hx3).le (log_ge_half hx3 hys) hB.le)
    have h := hS y (hx.trans hys) d ψ (by omega) hdy hne
    rw [Nat.floor_natCast, sum_range_succ_eq_sum_Ioc _ (by simp) y] at h
    exact h.trans ((div_log_rpow_le hA hC hx3 hys hyx).trans
      (le_add_of_nonneg_right (by positivity)))
  · push Not at hys
    have h7 : ∑ n ∈ Ioc 0 y, Λ n ≤ 7 * y := by
      have h := Chebyshev.psi_le_const_mul_self (x := (y : ℝ)) (Nat.cast_nonneg y)
      simp only [Chebyshev.psi, Nat.floor_natCast] at h
      have hl : Real.log 4 ≤ 3 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith [Nat.cast_nonneg (α := ℝ) y]
    calc ‖∑ n ∈ Ioc (0 : ℕ) y, ψ (n : ZMod d) * (Λ n : ℂ)‖
        ≤ ∑ n ∈ Ioc (0 : ℕ) y, Λ n := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
          exact mul_le_of_le_one_left vonMangoldt_nonneg (DirichletCharacter.norm_le_one _ _)
      _ ≤ 7 * y := h7
      _ ≤ _ := by nlinarith

/-- A maximizing cut-off `y ≤ x` for `|ψ(y, χ)|`. -/
private noncomputable def maxPoint (x : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) : ℕ :=
  Classical.choose (Finset.exists_mem_eq_sup' (nonempty_range_add_one (n := x))
    (fun y => ‖∑ n ∈ Ioc (0 : ℕ) y, χ (n : ZMod q) * (Λ n : ℂ)‖))

private theorem maxPoint_spec (x q : ℕ) (χ : DirichletCharacter ℂ q) :
    maxPoint x q χ ≤ x ∧ charMax x ⟨q, χ⟩ =
      ‖∑ n ∈ Ioc (0 : ℕ) (maxPoint x q χ), χ (n : ZMod q) * (Λ n : ℂ)‖ := by
  have h := Classical.choose_spec (Finset.exists_mem_eq_sup' (nonempty_range_add_one (n := x))
    (fun y => ‖∑ n ∈ Ioc (0 : ℕ) y, χ (n : ZMod q) * (Λ n : ℂ)‖))
  exact ⟨Nat.lt_succ_iff.mp (mem_range.mp h.1), h.2⟩

open Classical in
private theorem large_moduli_le {x Q : ℕ} (hx : 2 ≤ x) (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) {D : ℝ}
    (hD : 1 ≤ D) {CK : ℝ} (hCK : 0 < CK)
    (hK : ∀ (Q x : ℕ), 1 ≤ Q → Q ≤ x → 2 ≤ x →
      ∀ (Y : (q : ℕ) → DirichletCharacter ℂ q → ℕ), (∀ q χ, Y q χ ≤ x) →
        ∑ q ∈ Finset.Icc 1 Q, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            ‖∑ n ∈ Finset.Ioc 0 (Y q χ), χ n * (Λ n : ℂ)‖ ≤
          CK * ((x : ℝ) + (x : ℝ) ^ ((5 : ℝ) / 6) * Q + Real.sqrt x * (Q : ℝ) ^ 2) *
            Real.log x ^ 4) :
    ∑ d ∈ (Icc 1 Q).filter (fun d : ℕ => D < d), (1 : ℝ) / d.totient *
        ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), charMax x ⟨d, ψ⟩ ≤
      4 * (CK * Real.log x ^ 4 * x) / D +
        2 * (CK * Real.log x ^ 4 * (x : ℝ) ^ ((5 : ℝ) / 6)) * (Nat.log 2 Q + 1) +
        8 * (CK * Real.log x ^ 4 * Real.sqrt x) * Q := by
  have hL : 0 ≤ Real.log x ^ 4 := by positivity
  refine sum_inv_totient_mul_le_dyadic hQ1 hD _ (fun d => sum_nonneg fun ψ _ => charMax_nonneg x _)
    (by positivity) (by positivity) (by positivity) fun R hR1 hRQ => ?_
  have h := hK R x hR1 (hRQ.trans hQx) hx (maxPoint x) fun q χ => (maxPoint_spec x q χ).1
  calc ∑ d ∈ Icc 1 R, ((d : ℝ) / d.totient) *
        ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), charMax x ⟨d, ψ⟩
      = ∑ q ∈ Finset.Icc 1 R, ((q : ℝ) / (q.totient : ℝ)) *
          ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
            ‖∑ n ∈ Finset.Ioc 0 (maxPoint x q χ), χ n * (Λ n : ℂ)‖ := by
        refine sum_congr rfl fun q _ => ?_
        congr 1
        refine sum_congr rfl fun χ _ => ?_
        exact (maxPoint_spec x q χ).2
    _ ≤ _ := h
    _ = _ := by ring

/-- Pure algebra of the final estimate. -/
private theorem final_algebra {L a x s f p2 CT CP CS CK T Pi Sm Lg Q S : ℝ}
    (hL : 2 ≤ L) (ha : 1 ≤ a) (hx : 1 ≤ x) (hs : 0 ≤ s) (hss : s * s = x) (hsf : s ≤ f)
    (hE : a ^ 2 * L ^ 7 * f ≤ x) (hp2 : 1 ≤ p2)
    (hCT : 0 < CT) (hCK : 0 < CK)
    (hT : T ≤ 2 * CT * L)
    (hPi0 : 0 ≤ Pi) (hPi : Pi ≤ CP * (2 * p2) * x / (a * L) + 8 * s)
    (hSm0 : 0 ≤ Sm)
    (hSm : Sm ≤ (a * L ^ 5 / (32 * p2)) * (CS * (64 * p2 ^ 2) * x / (a ^ 2 * L ^ 6) + 8 * s))
    (hLg0 : 0 ≤ Lg)
    (hLg : Lg ≤ 4 * (CK * L ^ 4 * x) / (a * L ^ 5 / (32 * p2)) +
      2 * (CK * L ^ 4 * f) * (2 * L + 1) +
      8 * (CK * L ^ 4 * s) * Q)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ s / (a * L ^ 5))
    (hS : S ≤ T * Pi + T * (Sm + Lg) + Q ^ 2 * L) :
    S ≤ (4 * p2 * CT * CP + 4 * p2 * CT * CS + 256 * p2 * CT * CK + 16 * CT * CK + 1 +
      16 * CT + 16 * CT + 12 * CT * CK) * x / a := by
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := by linarith
  have hapos : 0 < a := by linarith
  -- basic comparisons
  have hf0 : 0 ≤ f := hs.trans hsf
  have hL7 : a * L ≤ a ^ 2 * L ^ 7 := by
    have : L ≤ L ^ 7 := le_self_pow₀ hL1 (by norm_num)
    have : a ≤ a ^ 2 := le_self_pow₀ ha (by norm_num)
    nlinarith
  have e1 : a * L * s ≤ x := by
    calc a * L * s ≤ a ^ 2 * L ^ 7 * f := by
          have := mul_le_mul hL7 hsf hs (by positivity); linarith
      _ ≤ x := hE
  have e2 : a ^ 2 * L ^ 6 * s ≤ x := by
    calc a ^ 2 * L ^ 6 * s ≤ a ^ 2 * L ^ 7 * f := by
          have h6 : L ^ 6 ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
          have : a ^ 2 * L ^ 6 ≤ a ^ 2 * L ^ 7 := by gcongr
          exact mul_le_mul this hsf hs (by positivity)
      _ ≤ x := hE
  have e3 : a * L ^ 6 * f ≤ x := by
    calc a * L ^ 6 * f ≤ a ^ 2 * L ^ 7 * f := by
          have h6 : L ^ 6 ≤ L ^ 7 := pow_le_pow_right₀ hL1 (by norm_num)
          have : a ≤ a ^ 2 := le_self_pow₀ ha (by norm_num)
          gcongr
      _ ≤ x := hE
  -- term bounds, each multiplied by a
  have t1 : a * (T * Pi) ≤ (4 * p2 * CT * CP + 16 * CT) * x := by
    have h1 : a * (T * Pi) ≤ a * ((2 * CT * L) * (CP * (2 * p2) * x / (a * L) + 8 * s)) := by
      gcongr
    have h2 : a * ((2 * CT * L) * (CP * (2 * p2) * x / (a * L) + 8 * s)) =
        4 * p2 * CT * CP * x + 16 * CT * (a * L * s) := by
      field_simp; ring
    have h3 : 16 * CT * (a * L * s) ≤ 16 * CT * x := by gcongr
    linarith only [h1, h2, h3]
  have t2 : a * (T * Sm) ≤ (4 * p2 * CT * CS + 16 * CT) * x := by
    have h1 : a * (T * Sm) ≤ a * ((2 * CT * L) *
        ((a * L ^ 5 / (32 * p2)) * (CS * (64 * p2 ^ 2) * x / (a ^ 2 * L ^ 6) + 8 * s))) := by
      gcongr
    have h2 : a * ((2 * CT * L) *
        ((a * L ^ 5 / (32 * p2)) * (CS * (64 * p2 ^ 2) * x / (a ^ 2 * L ^ 6) + 8 * s))) =
        4 * p2 * CT * CS * x + (CT / (2 * p2)) * (a ^ 2 * L ^ 6 * s) := by
      field_simp; ring
    have h3 : CT / (2 * p2) ≤ 16 * CT := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h4 : (CT / (2 * p2)) * (a ^ 2 * L ^ 6 * s) ≤ 16 * CT * x := by
      have : 0 ≤ a ^ 2 * L ^ 6 * s := by positivity
      calc (CT / (2 * p2)) * (a ^ 2 * L ^ 6 * s) ≤ (16 * CT) * (a ^ 2 * L ^ 6 * s) := by gcongr
        _ ≤ 16 * CT * x := by gcongr
    linarith only [h1, h2, h4]
  have t3 : a * (T * Lg) ≤ (256 * p2 * CT * CK + 16 * CT * CK + 12 * CT * CK) * x := by
    have h1 : a * (T * Lg) ≤ a * ((2 * CT * L) * (4 * (CK * L ^ 4 * x) / (a * L ^ 5 / (32 * p2)) +
        2 * (CK * L ^ 4 * f) * (2 * L + 1) + 8 * (CK * L ^ 4 * s) * Q)) := by
      gcongr
    have h2 : a * ((2 * CT * L) * (4 * (CK * L ^ 4 * x) / (a * L ^ 5 / (32 * p2)) +
        2 * (CK * L ^ 4 * f) * (2 * L + 1) + 8 * (CK * L ^ 4 * s) * Q)) =
        256 * p2 * CT * CK * x + 4 * CT * CK * (a * L ^ 5 * f * (2 * L + 1)) +
          16 * CT * CK * (a * L ^ 5 * s * Q) := by
      field_simp; ring
    have h3 : a * L ^ 5 * f * (2 * L + 1) ≤ 3 * x := by
      have : a * L ^ 5 * f * (2 * L + 1) ≤ a * L ^ 5 * f * (3 * L) := by
        have : 0 ≤ a * L ^ 5 * f := by positivity
        gcongr; linarith
      have h' : a * L ^ 5 * f * (3 * L) = 3 * (a * L ^ 6 * f) := by ring
      linarith only [this, h', e3]
    have h4 : a * L ^ 5 * s * Q ≤ x := by
      calc a * L ^ 5 * s * Q ≤ a * L ^ 5 * s * (s / (a * L ^ 5)) := by
            have : 0 ≤ a * L ^ 5 * s := by positivity
            gcongr
        _ = s * s := by field_simp
        _ = x := hss
    have hck : 0 ≤ CT * CK := by positivity
    have k1 : 4 * CT * CK * (a * L ^ 5 * f * (2 * L + 1)) ≤ 4 * CT * CK * (3 * x) := by gcongr
    have k2 : 16 * CT * CK * (a * L ^ 5 * s * Q) ≤ 16 * CT * CK * x := by gcongr
    linarith only [h1, h2, k1, k2]
  have t4 : a * (Q ^ 2 * L) ≤ x := by
    have hQ2 : Q ^ 2 ≤ (s / (a * L ^ 5)) ^ 2 := by gcongr
    have hb : a * ((s / (a * L ^ 5)) ^ 2 * L) = x / (a * L ^ 9) := by
      rw [← hss]; field_simp
    have hc : x / (a * L ^ 9) ≤ x := by
      apply div_le_self (by linarith)
      have : 1 ≤ L ^ 9 := one_le_pow₀ hL1
      nlinarith
    calc a * (Q ^ 2 * L) ≤ a * ((s / (a * L ^ 5)) ^ 2 * L) := by gcongr
      _ ≤ x := by rw [hb]; exact hc
  rw [le_div_iff₀ hapos]
  have hSa : S * a ≤ a * (T * Pi) + a * (T * Sm) + a * (T * Lg) + a * (Q ^ 2 * L) := by
    have := mul_le_mul_of_nonneg_left hS hapos.le
    linarith only [this]
  linarith only [hSa, t1, t2, t3, t4]

private theorem eventually_large (A XP XS : ℝ) : ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    3 ≤ x ∧ XP ≤ Real.sqrt x ∧ XS ≤ Real.sqrt x ∧ 2 ≤ Real.log x ∧
      (Real.log x ^ A) ^ 2 * Real.log x ^ 7 * (x : ℝ) ^ ((5 : ℝ) / 6) ≤ x := by
  have h1 : ∀ᶠ y : ℝ in atTop, XP ≤ Real.sqrt y :=
    (Real.tendsto_sqrt_atTop).eventually_ge_atTop XP
  have h2 : ∀ᶠ y : ℝ in atTop, XS ≤ Real.sqrt y :=
    (Real.tendsto_sqrt_atTop).eventually_ge_atTop XS
  have h3 : ∀ᶠ y : ℝ in atTop, 2 ≤ Real.log y := Real.tendsto_log_atTop.eventually_ge_atTop 2
  have h4 : ∀ᶠ y : ℝ in atTop, Real.log y ^ (2 * A + 7) ≤ y ^ ((1 : ℝ) / 6) := by
    have ho := (isLittleO_log_rpow_rpow_atTop (2 * A + 7) (by norm_num : (0 : ℝ) < 1 / 6))
    filter_upwards [ho.bound (by norm_num : (0 : ℝ) < 1), h3, eventually_gt_atTop 0]
      with y hy hy3 hy0
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] at hy
    exact hy
  have h5 : ∀ᶠ y : ℝ in atTop, (3 : ℝ) ≤ y := eventually_ge_atTop 3
  have hall : ∀ᶠ y : ℝ in atTop, XP ≤ Real.sqrt y ∧ XS ≤ Real.sqrt y ∧ 2 ≤ Real.log y ∧
      Real.log y ^ (2 * A + 7) ≤ y ^ ((1 : ℝ) / 6) ∧ (3 : ℝ) ≤ y :=
    h1.and (h2.and (h3.and (h4.and h5)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hall)
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨hp, hs, hl, hr, h3x⟩ := hN x hx
  refine ⟨by exact_mod_cast h3x, hp, hs, hl, ?_⟩
  have hL : 0 < Real.log x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have heq : (Real.log x ^ A) ^ 2 * Real.log x ^ 7 = Real.log x ^ (2 * A + 7) := by
    rw [← Real.rpow_natCast (Real.log x ^ A) 2, ← Real.rpow_mul hL.le,
      ← Real.rpow_natCast (Real.log x) 7, ← Real.rpow_add hL]
    push_cast; ring_nf
  rw [heq]
  calc Real.log x ^ (2 * A + 7) * (x : ℝ) ^ ((5 : ℝ) / 6)
      ≤ (x : ℝ) ^ ((1 : ℝ) / 6) * (x : ℝ) ^ ((5 : ℝ) / 6) := by
        gcongr
    _ = x := by
        rw [← Real.rpow_add hx0]; norm_num

open Classical in
/-- **Bombieri–Vinogradov theorem from the Siegel–Walfisz theorem.** The prime number theorem with
a power-of-logarithm error term and the Siegel–Walfisz bound for non-principal characters imply
the Bombieri–Vinogradov bound: for every $A > 0$ there are $C > 0$ and $x_0$ with
$\sum_{q \le \sqrt{x}/(\log x)^{A + 5}} \max_{y \le x} \max_{(a, q) = 1}
|\psi(y; q, a) - y/\varphi(q)| \le C x/(\log x)^A$ for all $x \ge x_0$.

Source: H. Davenport, *Multiplicative Number Theory*, 3rd ed., Chapter 28, Theorem. -/
theorem bombieriVinogradovBound_of_siegelWalfisz (hPNT : PrimeNumberTheoremLogPowerError)
    (hSW : SiegelWalfiszCharacterBound) : BombieriVinogradovBound := by
  intro A hA
  obtain ⟨CP, XP, hCP, hP⟩ := hPNT (A + 1) (by linarith)
  obtain ⟨CS, XS, hCS, hS⟩ := hSW (2 * A + 6) (A + 5) (by linarith) (by linarith)
  obtain ⟨CT, hCT, hT⟩ := sum_inv_totient_le
  obtain ⟨CK, hCK, hK⟩ := primitive_psi_maximal
  obtain ⟨N, hN⟩ := eventually_large A XP XS
  have hp2 : (1 : ℝ) ≤ 2 ^ A := Real.one_le_rpow (by norm_num) hA.le
  refine ⟨4 * 2 ^ A * CT * CP + 4 * 2 ^ A * CT * CS + 256 * 2 ^ A * CT * CK + 16 * CT * CK + 1 +
      16 * CT + 16 * CT + 12 * CT * CK, N, by positivity, fun x hx => ?_⟩
  obtain ⟨hx3, hXP, hXS, hL2, hE⟩ := hN x hx
  have hx1 : 1 ≤ x := by omega
  have hx2 : 2 ≤ x := by omega
  set L := Real.log x with hLdef
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set a := L ^ A with hadef
  have ha1 : 1 ≤ a := Real.one_le_rpow hL1 hA.le
  have hapos : 0 < a := by linarith
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  set s := Real.sqrt x with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = x := Real.mul_self_sqrt (by positivity)
  set f := (x : ℝ) ^ ((5 : ℝ) / 6) with hfdef
  have hsf : s ≤ f := by
    rw [hsdef, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1r (by norm_num)
  -- powers of the logarithm
  have hA5 : L ^ (A + 5) = a * L ^ 5 := by
    rw [Real.rpow_add hLpos, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hA1 : L ^ (A + 1) = a * L := by
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have h2A6 : L ^ (2 * A + 6) = a ^ 2 * L ^ 6 := by
    rw [Real.rpow_add hLpos, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      hadef, ← Real.rpow_natCast (L ^ A) 2, ← Real.rpow_mul hLpos.le]
    push_cast; ring_nf
  have hp2A1 : (2 : ℝ) ^ (A + 1) = 2 * 2 ^ A := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hp2A6 : (2 : ℝ) ^ (2 * A + 6) = 64 * (2 ^ A) ^ 2 := by
    rw [Real.rpow_add (by norm_num), show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← Real.rpow_natCast ((2 : ℝ) ^ A) 2, ← Real.rpow_mul (by norm_num)]
    push_cast; ring_nf
  have hD0 : (L / 2) ^ (A + 5) = a * L ^ 5 / (32 * 2 ^ A) := by
    rw [Real.div_rpow hLpos.le (by norm_num), hA5, Real.rpow_add (by norm_num),
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  -- the range of moduli
  set Q := ⌊s / L ^ (A + 5)⌋₊ with hQdef
  have hQr : (Q : ℝ) ≤ s / (a * L ^ 5) := by
    rw [← hA5]; exact Nat.floor_le (by positivity)
  have hQx : Q ≤ x := by
    have h1 : s / (a * L ^ 5) ≤ s := div_le_self hs0 (one_le_mul_of_one_le_of_one_le ha1
      (one_le_pow₀ hL1))
    have h2 : s ≤ x := by
      have : 1 ≤ s := Real.one_le_sqrt.mpr hx1r
      nlinarith
    exact_mod_cast hQr.trans (h1.trans h2)
  -- step 1: reduce to piErr and primitive characters
  have hstep := bvSum_le x A hx1 hQx
  -- step 2: split small and large conductors
  set D₀ : ℝ := (L / 2) ^ (A + 5) with hD0def
  have hD01 : 1 ≤ D₀ := Real.one_le_rpow (by linarith) (by linarith)
  set H : ℕ → ℝ := fun d => (1 : ℝ) / d.totient *
    ∑ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive), charMax x ⟨d, ψ⟩
    with hHdef
  have hH0 : ∀ d, 0 ≤ H d := fun d => mul_nonneg (by positivity)
    (sum_nonneg fun ψ _ => charMax_nonneg x _)
  have hsplit : ∑ d ∈ Icc 2 Q, H d = ∑ d ∈ (Icc 2 Q).filter (fun d : ℕ => (d : ℝ) ≤ D₀), H d +
      ∑ d ∈ (Icc 2 Q).filter (fun d : ℕ => D₀ < d), H d := by
    rw [← sum_filter_add_sum_filter_not (Icc 2 Q) (fun d : ℕ => (d : ℝ) ≤ D₀)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext d; simp [not_le]
  -- small conductors via Siegel–Walfisz
  set g₀ : ℝ := CS * 2 ^ (2 * A + 6) * x / L ^ (2 * A + 6) + 8 * s with hg₀
  have hsmall : ∑ d ∈ (Icc 2 Q).filter (fun d : ℕ => (d : ℝ) ≤ D₀), H d ≤ D₀ * g₀ := by
    have hg0 : 0 ≤ g₀ := by positivity
    have hterm : ∀ d ∈ (Icc 2 Q).filter (fun d : ℕ => (d : ℝ) ≤ D₀), H d ≤ g₀ := by
      intro d hd
      simp only [mem_filter, mem_Icc] at hd
      have : NeZero d := ⟨by omega⟩
      have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
      have hcard : ((univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card : ℝ) ≤
          d.totient := by
        have h1 := card_filter_le (univ : Finset (DirichletCharacter ℂ d))
          (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)
        have h2 : (univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
          rw [card_univ, ← Nat.card_eq_fintype_card]
          exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
        exact_mod_cast h2 ▸ h1
      have hb : ∀ ψ ∈ univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
          charMax x ⟨d, ψ⟩ ≤ g₀ := by
        intro ψ hψ
        have := charMax_le_of_small x d ψ hd.1.1 (mem_filter.mp hψ).2 (by linarith : 0 < 2 * A + 6)
          hCS hS (by linarith : 0 < A + 5) hXS hx3 hd.2
        simpa [hg₀] using this
      calc H d ≤ (1 : ℝ) / d.totient *
            ((univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card * g₀) := by
            simp only [hHdef]
            gcongr
            exact (sum_le_card_nsmul _ _ _ hb).trans_eq (nsmul_eq_mul _ _)
        _ ≤ (1 : ℝ) / d.totient * (d.totient * g₀) := by gcongr
        _ = g₀ := by field_simp
    calc ∑ d ∈ (Icc 2 Q).filter (fun d : ℕ => (d : ℝ) ≤ D₀), H d
        ≤ ((Icc 2 Q).filter (fun d : ℕ => (d : ℝ) ≤ D₀)).card * g₀ :=
          (sum_le_card_nsmul _ _ _ hterm).trans_eq (nsmul_eq_mul _ _)
      _ ≤ D₀ * g₀ := by
          gcongr
          have hsub : (Icc 2 Q).filter (fun d : ℕ => (d : ℝ) ≤ D₀) ⊆ Icc 1 ⌊D₀⌋₊ := by
            intro d hd
            simp only [mem_filter, mem_Icc] at hd ⊢
            exact ⟨by omega, Nat.le_floor hd.2⟩
          have := card_le_card hsub
          rw [Nat.card_Icc] at this
          calc (((Icc 2 Q).filter (fun d : ℕ => (d : ℝ) ≤ D₀)).card : ℝ) ≤ ⌊D₀⌋₊ := by
                exact_mod_cast (by omega : _ ≤ ⌊D₀⌋₊)
            _ ≤ D₀ := Nat.floor_le (by linarith)
  -- large conductors via the key estimate
  have hlarge : ∑ d ∈ (Icc 2 Q).filter (fun d : ℕ => D₀ < d), H d ≤
      4 * (CK * L ^ 4 * x) / D₀ + 2 * (CK * L ^ 4 * f) * (2 * L + 1) +
        8 * (CK * L ^ 4 * s) * Q := by
    have hrhs0 : 0 ≤ 4 * (CK * L ^ 4 * x) / D₀ + 2 * (CK * L ^ 4 * f) * (2 * L + 1) +
        8 * (CK * L ^ 4 * s) * Q := by positivity
    rcases Nat.eq_zero_or_pos Q with hQ0 | hQ1
    · rw [hQ0, Icc_eq_empty_of_lt (by norm_num), filter_empty, sum_empty]; positivity
    have hsub := sum_le_sum_of_subset_of_nonneg (f := H)
      (filter_subset_filter (fun d : ℕ => D₀ < d)
        (Icc_subset_Icc_left (b := Q) (by norm_num : 1 ≤ 2)))
      fun d _ _ => hH0 d
    refine hsub.trans ((large_moduli_le hx2 hQ1 hQx hD01 hCK hK).trans ?_)
    have hlog : ((Nat.log 2 Q : ℕ) : ℝ) + 1 ≤ 2 * L + 1 := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 Q) ≤ x := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : Q ≠ 0)).trans hQx
      have h2 : (Nat.log 2 Q : ℝ) * Real.log 2 ≤ L := by
        rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
      have h3 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have h4 : (0 : ℝ) ≤ (Nat.log 2 Q : ℝ) := Nat.cast_nonneg _
      nlinarith only [h2, h3, h4]
    have hf : (x : ℝ) ^ ((5 : ℝ) / 6) = f := rfl
    rw [hf]
    gcongr
  -- step 3: algebra
  have hsum := hstep
  rw [hsplit] at hsum
  have hTb : ∑ k ∈ Icc 1 Q, (1 : ℝ) / k.totient ≤ 2 * CT * L := by
    refine (hT Q).trans ?_
    have : Real.log Q ≤ L := by
      rcases Nat.eq_zero_or_pos Q with hQ0 | hQ1
      · rw [hQ0, Nat.cast_zero, Real.log_zero]; linarith
      · exact Real.log_le_log (by exact_mod_cast hQ1) (by exact_mod_cast hQx)
    calc CT * (1 + Real.log Q) ≤ CT * (1 + L) := by gcongr
      _ ≤ 2 * CT * L := by nlinarith only [hCT, hL1]
  have hPi := piErr_le x (by linarith : 0 < A + 1) hCP hP hXP hx3
  rw [hp2A1, hA1] at hPi
  have eqSm : D₀ * g₀ = a * L ^ 5 / (32 * 2 ^ A) *
      (CS * (64 * (2 ^ A) ^ 2) * x / (a ^ 2 * L ^ 6) + 8 * s) := by
    rw [hD0, hg₀, hp2A6, h2A6]
  have hSm := hsmall.trans_eq eqSm
  have eqLg : 4 * (CK * L ^ 4 * x) / D₀ + 2 * (CK * L ^ 4 * f) * (2 * L + 1) +
      8 * (CK * L ^ 4 * s) * Q = 4 * (CK * L ^ 4 * x) / (a * L ^ 5 / (32 * 2 ^ A)) +
      2 * (CK * L ^ 4 * f) * (2 * L + 1) + 8 * (CK * L ^ 4 * s) * Q := by
    rw [hD0]
  have hLg := hlarge.trans_eq eqLg
  have key := final_algebra (L := L) (a := a) (x := x) (s := s) (f := f) (p2 := 2 ^ A) (CT := CT)
    (CP := CP) (CS := CS) (CK := CK) (Q := Q) hL2 ha1 hx1r hs0 hss hsf
    (by simpa [hadef] using hE) hp2 hCT hCK hTb (piErr_nonneg x) (by
      rw [show CP * (2 * 2 ^ A) * x / (a * L) = CP * (2 * 2 ^ A) * x / (a * L) from rfl]
      exact hPi)
    (sum_nonneg fun d _ => hH0 d) hSm (sum_nonneg fun d _ => hH0 d) hLg (Nat.cast_nonneg Q) hQr
    hsum
  simpa [hadef] using key

end MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradov
