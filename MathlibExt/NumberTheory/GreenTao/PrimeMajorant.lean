/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RelativeSzemeredi
public import MathlibExt.NumberTheory.GreenTao.LinearFormsEstimate

import Mathlib.Tactic

/-!
# The pseudorandom majorant of the `W`-tricked primes

This file constructs the majorizing measure `ν_{W, b, R} : ZMod N → [0, ∞)` of the Green–Tao
theorem from the smoothed truncated divisor sums `Λ_{χ, R}` (`smoothDivisorSum`), and proves that
it satisfies the `(m + 2)`-linear forms condition with any fixed error `η > 0` and dominates a
constant multiple of the `W`-tricked prime weight. These are finite-error quantitative variants
of Conlon–Fox–Zhao, Sections 8–9 (Propositions 8.4 and 8.1), stated with explicit thresholds
rather than as the literal asymptotic statements there.

## Main declarations

* `majorantExponent m`, `majorantScale m`: the exponent `γ_m` of the truncation level
  `R = N ^ γ_m` and the majorization constant `δ_m`.
* `primeMajorant W b R`: the majorant, equal to `φ(W) / (W c_χ log R) * Λ_{χ, R}(W n + b) ^ 2` on
  the strict upper half `N / 2 < n.val` and to `1` elsewhere. An arithmetic progression whose
  terms all lie in the strict upper half lifts to an arithmetic progression in `ℕ` after possibly
  reversing the order of its terms.
* `primeMajorant_linear_forms`: a finite-error quantitative variant of Proposition 8.4.
* `exists_prime_majorant`: a finite-error quantitative variant of Proposition 8.1.

## Proof outline

Write the expectation in the linear forms condition as an expectation over `(ZMod N)^t`,
`t = 2 (m + 2)`, of a product of `ν` along integer linear forms. By translation invariance it is
the average, over all corners `c`, of the average over the integer box `c + [0, S)^t` with
`S ≈ R ^ (10 K + 1)`. When no form comes within `(m + 1)^2 S` of a boundary point (`0` or `N / 2`
modulo `N`) at the corner, every factor of `ν` on the box is either `1` or a normalized square of
`Λ_{χ, R}` along an affine form with shift coprime to `W`, and the linear forms estimate
(`linear_forms_estimate`) applies. Every form has a coefficient `±1`, so the corners near a
boundary have density `O(S / N)`; on those boxes the crude bound `ν ≤ 1 + R ^ 3 / c_χ` suffices,
since `N = R ^ (2 (10 K + 1))`.

## References

* B. Green and T. Tao, *The primes contain arbitrarily long arithmetic progressions*, Ann. of
  Math. 167 (2008).
* T. Tao, *The Gaussian primes contain arbitrarily shaped constellations*, J. Anal. Math. 99
  (2006).
* D. Conlon, J. Fox and Y. Zhao, *The Green–Tao theorem: an exposition*, EMS Surv. Math. Sci. 1
  (2014), 257–291, arXiv:1403.2957v2, Propositions 8.1 and 8.4.
-/

namespace MathlibExt.NumberTheory.GreenTao

open Finset
open MathlibExt.Combinatorics.Additive
open scoped BigOperators

@[expose] public section

/-- Exponent `γ_m = 1 / (2 * (10 * ((m + 2) * 2 ^ (m + 1)) + 1))` controlling the truncation
level `R = N ^ γ_m` of the smooth divisor sum for `(m + 2)`-term arithmetic progressions
(Conlon–Fox–Zhao, Proposition 8.4). -/
public noncomputable def majorantExponent (m : ℕ) : ℝ :=
  1 / (2 * (10 * ((m + 2) * 2 ^ (m + 1)) + 1 : ℕ) : ℝ)

/-- Majorization constant `δ_m = majorantExponent m / (2 * cChi) > 0`, independent of `w`, `b`,
and `N` (Conlon–Fox–Zhao, Proposition 8.1). -/
public noncomputable def majorantScale (m : ℕ) : ℝ :=
  majorantExponent m / (2 * cChi)

/-- The majorizing measure `ν_{W, b, R} : ZMod N → ℝ` (Conlon–Fox–Zhao, Proposition 8.4,
Eq. (26)). On the strict upper half-interval `{n : ZMod N | N / 2 < n.val}`, `primeMajorant W b R n`
equals `(Nat.totient W / (W * cChi * Real.log R)) * (smoothDivisorSum R (W * n.val + b)) ^ 2`;
outside it, it equals `1`. It takes values in `[0, ∞)` when `1 < R` (`primeMajorant_nonneg`). -/
public noncomputable def primeMajorant (W b : ℕ) (R : ℝ) {N : ℕ} [NeZero N]
    (n : ZMod N) : ℝ :=
  if N / 2 < n.val then
    (Nat.totient W : ℝ) / ((W : ℝ) * cChi * Real.log R) *
      (smoothDivisorSum R ((W : ℤ) * (n.val : ℤ) + (b : ℤ))) ^ 2
  else 1

/-- The truncation exponent `γ_m` is positive. -/
public theorem majorantExponent_pos (m : ℕ) : 0 < majorantExponent m := by
  unfold majorantExponent
  positivity

/-- The majorization constant `δ_m` is positive. -/
public theorem majorantScale_pos (m : ℕ) : 0 < majorantScale m :=
  div_pos (majorantExponent_pos m) (mul_pos two_pos cChi_pos)

/-- The majorant is nonnegative once `R > 1`. -/
public theorem primeMajorant_nonneg (W b : ℕ) {R : ℝ} (hR : 1 < R) {N : ℕ} [NeZero N]
    (n : ZMod N) : 0 ≤ primeMajorant W b R n := by
  unfold primeMajorant
  split_ifs
  · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      cChi_pos.le) (Real.log_nonneg hR.le))) (sq_nonneg _)
  · exact zero_le_one

/-! ### The coefficient matrix of the linear forms condition -/

/-- The points of the cubes of all faces: a face `j` and a vertex `ω` of its cube. -/
private abbrev Pt (m : ℕ) : Type := Fin (m + 2) × (Fin (m + 1) → Bool)

/-- The variables `x_{l, σ}` of the linear forms condition. -/
private abbrev Var (m : ℕ) : Type := Fin (m + 2) × Bool

/-- The coefficient of the variable `v` in the linear form attached to `p = (j, ω)`:
`j - l` if `v = (l, ω i)` with `l = j.succAbove i`, and `0` otherwise. -/
private def apCoeff (m : ℕ) (p : Pt m) (v : Var m) : ℤ :=
  ∑ i : Fin (m + 1), if (p.1.succAbove i, p.2 i) = v then ((p.1 : ℤ) - (p.1.succAbove i : ℤ))
    else 0

private theorem apCoeff_sum {m : ℕ} {Rg : Type*} [CommRing Rg] (p : Pt m) (y : Var m → Rg) :
    ∑ v, (apCoeff m p v : Rg) * y v =
      ∑ i : Fin (m + 1), (((p.1 : ℤ) - (p.1.succAbove i : ℤ) : ℤ) : Rg) *
        y (p.1.succAbove i, p.2 i) := by
  simp only [apCoeff, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [apply_ite (Int.cast : ℤ → Rg), ite_mul]

private theorem apCoeff_apply_self {m : ℕ} (j : Fin (m + 2)) (ω : Fin (m + 1) → Bool)
    (i : Fin (m + 1)) : apCoeff m (j, ω) (j.succAbove i, ω i) = (j : ℤ) - (j.succAbove i : ℤ) := by
  unfold apCoeff
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    rw [ite_eq_right]
    intro h
    exact hi' (Fin.succAbove_right_injective (congrArg Prod.fst h))
  · simp

private theorem apCoeff_fst_self {m : ℕ} (j : Fin (m + 2)) (ω : Fin (m + 1) → Bool) (σ : Bool) :
    apCoeff m (j, ω) (j, σ) = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => Fin.succAbove_ne j i (congrArg Prod.fst h)

private theorem coef_ne_zero {m : ℕ} (j : Fin (m + 2)) (i : Fin (m + 1)) :
    (j : ℤ) - (j.succAbove i : ℤ) ≠ 0 := by
  intro h
  exact Fin.succAbove_ne j i (Fin.ext (by omega))

private theorem apCoeff_exists_ne {m : ℕ} (p : Pt m) : ∃ v, apCoeff m p v ≠ 0 := by
  obtain ⟨j, ω⟩ := p
  exact ⟨(j.succAbove 0, ω 0), by rw [apCoeff_apply_self]; exact coef_ne_zero j 0⟩

private theorem apCoeff_separate {m : ℕ} {p₁ p₂ : Pt m} (h : p₁ ≠ p₂) :
    ∃ v, apCoeff m p₁ v ≠ 0 ∧ apCoeff m p₂ v = 0 := by
  obtain ⟨j₁, ω₁⟩ := p₁
  obtain ⟨j₂, ω₂⟩ := p₂
  by_cases hj : j₁ = j₂
  · subst hj
    have hω : ω₁ ≠ ω₂ := fun h' => h (by rw [h'])
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hω
    refine ⟨(j₁.succAbove i, ω₁ i), ?_, ?_⟩
    · rw [apCoeff_apply_self]; exact coef_ne_zero j₁ i
    · refine Finset.sum_eq_zero fun i' _ => ite_eq_right fun h' => ?_
      simp only [Prod.mk.injEq] at h'
      have := Fin.succAbove_right_injective h'.1
      subst this
      exact hi h'.2.symm
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    refine ⟨(j₁.succAbove i, ω₁ i), ?_, ?_⟩
    · rw [apCoeff_apply_self]; exact coef_ne_zero j₁ i
    · rw [hi]; exact apCoeff_fst_self j₂ ω₂ (ω₁ i)

private theorem exists_coef_unit {m : ℕ} (j : Fin (m + 2)) :
    ∃ i : Fin (m + 1), (j : ℤ) - (j.succAbove i : ℤ) = 1 ∨ (j : ℤ) - (j.succAbove i : ℤ) = -1 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · refine ⟨Fin.last m, Or.inl ?_⟩
    rw [Fin.succAbove_last]
    simp
  · refine ⟨k, Or.inr ?_⟩
    rw [Fin.succAbove_castSucc_self]
    simp

private theorem sum_abs_apCoeff_le {m : ℕ} (p : Pt m) :
    ∑ v, |apCoeff m p v| ≤ ((m + 1) ^ 2 : ℕ) := by
  calc ∑ v, |apCoeff m p v|
      ≤ ∑ v, ∑ i : Fin (m + 1), |if (p.1.succAbove i, p.2 i) = v then
          ((p.1 : ℤ) - (p.1.succAbove i : ℤ)) else 0| :=
        Finset.sum_le_sum fun v _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (m + 1), |(p.1 : ℤ) - (p.1.succAbove i : ℤ)| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [apply_ite (fun z : ℤ => |z|), abs_zero, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
    _ ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℤ) := Finset.sum_le_sum fun i _ => by
        have h1 := p.1.isLt
        have h2 := (p.1.succAbove i).isLt
        rw [abs_le]
        constructor <;> push_cast <;> omega
    _ = ((m + 1) ^ 2 : ℕ) := by simp; ring

/-! ### The linear forms estimate for arbitrary index types -/

/-- The linear forms estimate (`linear_forms_estimate`) with forms and variables indexed by
arbitrary finite types, for a separated system of forms. -/
private theorem lfe_index {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (L : ι → κ → ℤ) (hL0 : ∀ i, ∃ v, L i v ≠ 0)
    (hL : ∀ i₁ i₂, i₁ ≠ i₂ → ∃ v, L i₁ v ≠ 0 ∧ L i₂ v = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ b : ι → ℤ, (∀ i, Nat.Coprime (b i).natAbs (primorial w)) →
      ∀ (a : κ → ℤ) (S : ℕ), R ^ (10 * Fintype.card ι + 1) ≤ (S : ℝ) →
        |(∑ x ∈ Fintype.piFinset (fun v => Finset.Ico (a v) (a v + (S : ℤ))),
            ∏ i : ι, ((Nat.totient (primorial w) : ℝ) / ((primorial w : ℝ) * cChi * Real.log R) *
              (smoothDivisorSum R ((primorial w : ℤ) * (∑ v, L i v * x v) + b i)) ^ 2)) /
          ((S : ℝ) ^ Fintype.card κ) - 1| ≤ ε := by
  classical
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let L' : Fin (Fintype.card ι) → Fin (Fintype.card κ) → ℤ := fun k r => L (eι k) (eκ r)
  have hL' : NoProportionalForms L' := by
    refine ⟨fun k => ?_, fun k₁ k₂ hk c₁ c₂ hc => ?_⟩
    · obtain ⟨v, hv⟩ := hL0 (eι k)
      exact ⟨eκ.symm v, by simpa [L'] using hv⟩
    · obtain ⟨v, hv1, hv2⟩ := hL (eι k₁) (eι k₂) (eι.injective.ne hk)
      have h1 := hc (eκ.symm v)
      simp only [L', Equiv.apply_symm_apply, hv2, mul_zero, add_zero] at h1
      have hc1 : c₁ = 0 := (mul_eq_zero.mp h1).resolve_right hv1
      obtain ⟨v', hv'⟩ := hL0 (eι k₂)
      have h2 := hc (eκ.symm v')
      simp only [L', Equiv.apply_symm_apply, hc1, zero_mul, zero_add] at h2
      exact ⟨hc1, (mul_eq_zero.mp h2).resolve_right hv'⟩
  obtain ⟨w₀, hw₀⟩ := linear_forms_estimate L' hL' ε hε
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨R₀, hR₀e, hR₀⟩ := hw₀ w hw
  refine ⟨R₀, hR₀e, fun R hR b hb a S hS => ?_⟩
  have key := hR₀ R hR (fun k => b (eι k)) (fun k => hb _) (fun r => a (eκ r)) (fun _ => S)
    (fun _ => hS)
  simp only [thetaForm, Fintype.card_piFinset, Int.card_Ico, add_sub_cancel_left,
    Int.toNat_natCast, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_pow] at key
  refine (le_of_eq ?_).trans key
  congr 3
  refine Finset.sum_nbij' (fun x r => x (eκ r)) (fun x' v => x' (eκ.symm v)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx ⊢
    exact fun r => hx (eκ r)
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx ⊢
    intro v
    simpa using hx (eκ.symm v)
  · intro x _
    funext v
    simp
  · intro x _
    funext r
    simp
  · intro x _
    rw [← eι.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← eκ.sum_comp (fun v => L (eι k) v * x v)]

/-- The normalized box average of the products of squared divisor sums along the forms `p ∈ U`
with shifts `β`, over the box `∏_v [a_v, a_v + S)`. -/
private noncomputable def boxAvg (m W : ℕ) (R : ℝ) (U : Finset (Pt m)) (β : Pt m → ℤ)
    (a : Var m → ℤ) (S : ℕ) : ℝ :=
  (∑ x ∈ Fintype.piFinset (fun v => Finset.Ico (a v) (a v + (S : ℤ))),
    ∏ p ∈ U, ((Nat.totient W : ℝ) / ((W : ℝ) * cChi * Real.log R) *
      (smoothDivisorSum R ((W : ℤ) * (∑ v, apCoeff m p v * x v) + β p)) ^ 2)) /
    ((S : ℝ) ^ Fintype.card (Var m))

/-- The linear forms estimate along every subfamily of the forms of the linear forms condition,
uniformly in the subfamily. -/
private theorem subset_estimate (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∀ U : Finset (Pt m), ∀ β : Pt m → ℤ, (∀ p, Nat.Coprime (β p).natAbs (primorial w)) →
      ∀ (a : Var m → ℤ) (S : ℕ), R ^ (10 * U.card + 1) ≤ (S : ℝ) →
        |boxAvg m (primorial w) R U β a S - 1| ≤ ε := by
  classical
  have h : ∀ U : Finset (Pt m), ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ β : Pt m → ℤ, (∀ p, Nat.Coprime (β p).natAbs (primorial w)) →
      ∀ (a : Var m → ℤ) (S : ℕ), R ^ (10 * U.card + 1) ≤ (S : ℝ) →
        |boxAvg m (primorial w) R U β a S - 1| ≤ ε := by
    intro U
    obtain ⟨w₀, hw₀⟩ := lfe_index (fun (p : U) v => apCoeff m p v)
      (fun p => apCoeff_exists_ne (p : Pt m))
      (fun p₁ p₂ h => apCoeff_separate (Subtype.coe_injective.ne h)) ε hε
    refine ⟨w₀, fun w hw => ?_⟩
    obtain ⟨R₀, hR₀e, hR₀⟩ := hw₀ w hw
    refine ⟨R₀, hR₀e, fun R hR β hβ a S hS => ?_⟩
    have := hR₀ R hR (fun p => β p) (fun p => hβ p) a S (by rwa [Fintype.card_coe])
    unfold boxAvg
    refine (le_of_eq ?_).trans this
    congr 3
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_coe_sort U]
  choose w₀ hw₀ using h
  refine ⟨Finset.univ.sup w₀, fun w hw => ?_⟩
  have h2 : ∀ U : Finset (Pt m), ∃ R₀ : ℝ, Real.exp 1 ≤ R₀ ∧
      ∀ R : ℝ, R₀ ≤ R → ∀ β : Pt m → ℤ, (∀ p, Nat.Coprime (β p).natAbs (primorial w)) →
      ∀ (a : Var m → ℤ) (S : ℕ), R ^ (10 * U.card + 1) ≤ (S : ℝ) →
        |boxAvg m (primorial w) R U β a S - 1| ≤ ε := fun U =>
    hw₀ U w (le_trans (Finset.le_sup (Finset.mem_univ U)) hw)
  choose R₀ hR₀e hR₀ using h2
  have hsum : 0 ≤ ∑ U, |R₀ U| := Finset.sum_nonneg fun U _ => abs_nonneg _
  refine ⟨Real.exp 1 + ∑ U, |R₀ U|, by linarith, fun R hR U => hR₀ U R (le_trans ?_ hR)⟩
  have h3 := Finset.single_le_sum (fun U (_ : U ∈ Finset.univ) => abs_nonneg (R₀ U))
    (Finset.mem_univ U)
  have h4 := le_abs_self (R₀ U)
  have h5 := Real.exp_pos 1
  linarith

/-! ### Bounds for the majorant -/

/-- The crude bound `|Λ_{χ, R}(n)| ≤ R log R`. -/
private theorem abs_smoothDivisorSum_le {R : ℝ} (hR : 1 ≤ R) (n : ℤ) :
    |smoothDivisorSum R n| ≤ R * Real.log R := by
  unfold smoothDivisorSum
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  rw [abs_mul, abs_of_nonneg hlog, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hlog
  calc |∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ n),
        (ArithmeticFunction.moebius d : ℝ) * chi (Real.log (d : ℝ) / Real.log R)|
      ≤ ∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ n), (1 : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
        rw [abs_mul]
        have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := d)
          exact_mod_cast this
        have h2 : |chi (Real.log (d : ℝ) / Real.log R)| ≤ 1 := by
          rw [abs_of_nonneg (chi_nonneg _)]
          exact chi_le_one _
        nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ),
          abs_nonneg (chi (Real.log (d : ℝ) / Real.log R))]
    _ ≤ R := by
        rw [Finset.sum_const, nsmul_one]
        calc (((Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ => (d : ℤ) ∣ n)).card : ℝ)
            ≤ ((Finset.Icc 1 ⌊R⌋₊).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
          _ = (⌊R⌋₊ : ℝ) := by simp
          _ ≤ R := Nat.floor_le (by linarith)

/-- The crude bound `ν ≤ 1 + R ^ 3 / c_χ`. -/
private theorem primeMajorant_le (W b : ℕ) (hW : 0 < W) {R : ℝ} (hR : 1 < R) {N : ℕ} [NeZero N]
    (n : ZMod N) : primeMajorant W b R n ≤ 1 + R ^ 3 / cChi := by
  have hc := cChi_pos
  have hR3 : 0 ≤ R ^ 3 / cChi := div_nonneg (by positivity) hc.le
  unfold primeMajorant
  split_ifs
  · have hlog : 0 < Real.log R := Real.log_pos hR
    have hWr : (0 : ℝ) < W := by exact_mod_cast hW
    have hden : 0 < (W : ℝ) * cChi * Real.log R := mul_pos (mul_pos hWr hc) hlog
    have hΛ := abs_smoothDivisorSum_le hR.le ((W : ℤ) * (n.val : ℤ) + (b : ℤ))
    have hsq : (smoothDivisorSum R ((W : ℤ) * (n.val : ℤ) + (b : ℤ))) ^ 2 ≤
        (R * Real.log R) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hΛ 2
    have hφ : (Nat.totient W : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
    have hlogR : Real.log R ≤ R := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    calc (Nat.totient W : ℝ) / ((W : ℝ) * cChi * Real.log R) *
          (smoothDivisorSum R ((W : ℤ) * (n.val : ℤ) + (b : ℤ))) ^ 2
        ≤ (W : ℝ) / ((W : ℝ) * cChi * Real.log R) * (R * Real.log R) ^ 2 :=
          mul_le_mul (div_le_div_of_nonneg_right hφ hden.le) hsq (sq_nonneg _)
            (div_nonneg hWr.le hden.le)
      _ = R ^ 2 * Real.log R / cChi := by field_simp
      _ ≤ R ^ 3 / cChi := by
          refine div_le_div_of_nonneg_right ?_ hc.le
          have : 0 ≤ R ^ 2 := sq_nonneg R
          nlinarith
      _ ≤ 1 + R ^ 3 / cChi := by linarith
  · linarith

/-! ### Linear forms on `ZMod N` and good corners -/

/-- The linear form `ψ_p(y) = ∑_v apCoeff p v * y_v` on `ZMod N`. -/
private def apForm (m N : ℕ) (p : Pt m) (y : Var m → ZMod N) : ZMod N :=
  ∑ v, (apCoeff m p v : ZMod N) * y v

/-- A residue `v` is good at scale `D` if `[v - D, v + D]` stays inside `[0, N / 2]` or inside
`(N / 2, N)`. -/
private def goodVal (N D v : ℕ) : Prop :=
  (D ≤ v ∧ v + D ≤ N / 2) ∨ (N / 2 + D < v ∧ v + D < N)

open scoped Classical in
/-- At most `4 D` residues are bad at scale `D`. -/
private theorem card_bad_le (N D : ℕ) [NeZero N] :
    (Finset.univ.filter fun n : ZMod N => ¬ goodVal N D n.val).card ≤ 4 * D := by
  calc (Finset.univ.filter fun n : ZMod N => ¬ goodVal N D n.val).card
      ≤ (Finset.range D ∪ Finset.Ico (N / 2 + 1 - D) (N / 2 + D + 1) ∪
          Finset.Ico (N - D) N).card := by
        refine Finset.card_le_card_of_injOn ZMod.val (fun n hn => ?_)
          (ZMod.val_injective N).injOn
        have hn' : ¬ goodVal N D n.val := by simpa using hn
        have := ZMod.val_lt n
        unfold goodVal at hn'
        rw [Finset.mem_coe]
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
    _ ≤ (Finset.range D ∪ Finset.Ico (N / 2 + 1 - D) (N / 2 + D + 1)).card +
          (Finset.Ico (N - D) N).card := Finset.card_union_le _ _
    _ ≤ (Finset.range D).card + (Finset.Ico (N / 2 + 1 - D) (N / 2 + D + 1)).card +
          (Finset.Ico (N - D) N).card := by
        gcongr
        exact Finset.card_union_le _ _
    _ ≤ 4 * D := by
        simp only [Finset.card_range, Nat.card_Ico]
        omega

/-- Every form has a coefficient `±1`, so `ψ_p(c)` is equidistributed on `ZMod N`. -/
private theorem expect_apForm {m N : ℕ} [NeZero N] (p : Pt m) (g : ZMod N → ℝ) :
    𝔼 c : Var m → ZMod N, g (apForm m N p c) = 𝔼 n : ZMod N, g n := by
  classical
  obtain ⟨i, hi⟩ := exists_coef_unit p.1
  set v₀ : Var m := (p.1.succAbove i, p.2 i) with hv₀
  set ε : ZMod N := ((apCoeff m p v₀ : ℤ) : ZMod N) with hεdef
  have hε : ε * ε = 1 := by
    have h : apCoeff m p v₀ = (p.1 : ℤ) - (p.1.succAbove i : ℤ) := apCoeff_apply_self p.1 p.2 i
    rw [hεdef, h]
    rcases hi with h1 | h1 <;> rw [h1] <;> simp
  have hlin : ∀ (c : Var m → ZMod N) (t : ZMod N),
      apForm m N p (c + Pi.single v₀ t) = apForm m N p c + ε * t := by
    intro c t
    simp only [apForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    simp [Pi.single_apply, hεdef]
  have hshift : ∀ t : ZMod N, 𝔼 c : Var m → ZMod N, g (apForm m N p (c + Pi.single v₀ t)) =
      𝔼 c : Var m → ZMod N, g (apForm m N p c) := fun t =>
    Fintype.expect_equiv (Equiv.addRight (Pi.single v₀ t)) _ _ fun c => rfl
  have hline : ∀ a : ZMod N, 𝔼 t : ZMod N, g (a + ε * t) = 𝔼 n : ZMod N, g n := by
    intro a
    refine Fintype.expect_bijective (fun t => a + ε * t) ?_ _ _ fun t => rfl
    refine Finite.injective_iff_bijective.mp fun t₁ t₂ h => ?_
    have h' : ε * t₁ = ε * t₂ := add_left_cancel h
    calc t₁ = ε * (ε * t₁) := by rw [← mul_assoc, hε, one_mul]
      _ = ε * (ε * t₂) := by rw [h']
      _ = t₂ := by rw [← mul_assoc, hε, one_mul]
  calc 𝔼 c : Var m → ZMod N, g (apForm m N p c)
      = 𝔼 t : ZMod N, 𝔼 c : Var m → ZMod N, g (apForm m N p (c + Pi.single v₀ t)) := by
        simp_rw [hshift]
        rw [Fintype.expect_const]
    _ = 𝔼 c : Var m → ZMod N, 𝔼 t : ZMod N, g (apForm m N p c + ε * t) := by
        rw [Finset.expect_comm]
        simp_rw [hlin]
    _ = 𝔼 n : ZMod N, g n := by
        simp_rw [hline]
        rw [Fintype.expect_const]

/-- Shifting a residue coprime to `W` by a multiple of `W` keeps it coprime to `W`. -/
private theorem coprime_shift {b W : ℕ} (hb : Nat.Coprime b W) (k : ℤ) :
    Nat.Coprime ((b : ℤ) - (W : ℤ) * k).natAbs W := by
  have h1 : IsCoprime (b : ℤ) (W : ℤ) := Nat.isCoprime_iff_coprime.mpr hb
  have h2 : IsCoprime ((b : ℤ) - (W : ℤ) * k) (W : ℤ) := by
    have := h1.add_mul_left_left (-k)
    rwa [mul_neg, ← sub_eq_add_neg] at this
  exact Int.isCoprime_iff_gcd_eq_one.mp h2

/-- Translation invariance: the average over `(ZMod N)^κ` is the average over all corners `c` of
the average over the integer box `∏_v [c_v, c_v + S)`. -/
private theorem expect_eq_expect_box {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ} [NeZero N]
    (Φ : (κ → ZMod N) → ℝ) {S : ℕ} (hS : 0 < S) :
    𝔼 y, Φ y = 𝔼 c : κ → ZMod N, (∑ x ∈ Fintype.piFinset
      (fun v => Finset.Ico ((c v).val : ℤ) ((c v).val + (S : ℤ))), Φ (fun v => (x v : ZMod N))) /
        (S : ℝ) ^ Fintype.card κ := by
  have hbox : ∀ c : κ → ZMod N, (∑ x ∈ Fintype.piFinset
      (fun v => Finset.Ico ((c v).val : ℤ) ((c v).val + (S : ℤ))), Φ (fun v => (x v : ZMod N))) =
      ∑ z ∈ Fintype.piFinset (fun _ : κ => Finset.Ico (0 : ℤ) S),
        Φ (c + fun v => (z v : ZMod N)) := by
    intro c
    refine Finset.sum_nbij' (fun x v => x v - (c v).val) (fun z v => (c v).val + z v)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hx ⊢
      intro v
      have := hx v
      omega
    · intro z hz
      simp only [Fintype.mem_piFinset, Finset.mem_Ico] at hz ⊢
      intro v
      have := hz v
      omega
    · intro x _
      funext v
      ring
    · intro z _
      funext v
      ring
    · intro x _
      congr 1
      funext v
      simp
  have hcard : ((Fintype.piFinset (fun _ : κ => Finset.Ico (0 : ℤ) S)).card : ℝ) =
      (S : ℝ) ^ Fintype.card κ := by
    rw [Fintype.card_piFinset]
    simp
  have hS' : (S : ℝ) ^ Fintype.card κ ≠ 0 := by positivity
  simp_rw [hbox]
  rw [← Finset.expect_div, Finset.expect_sum_comm]
  have hshift : ∀ z : κ → ℤ, 𝔼 c : κ → ZMod N, Φ (c + fun v => (z v : ZMod N)) = 𝔼 y, Φ y :=
    fun z => Fintype.expect_equiv (Equiv.addRight fun v => (z v : ZMod N)) _ _ fun c => rfl
  simp_rw [hshift]
  rw [Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp

/-- On a box whose corner is good for the form `p`, the majorant along `p` is either `1` or a
normalized squared divisor sum along an affine form with shift `b - W N q`. -/
private theorem primeMajorant_good {m N : ℕ} [NeZero N] (W b : ℕ) (R : ℝ) (p : Pt m)
    (c : Var m → ZMod N) (S D : ℕ) (hD : (m + 1) ^ 2 * S ≤ D)
    (hg : goodVal N D (apForm m N p c).val) (x : Var m → ℤ)
    (hx : x ∈ Fintype.piFinset (fun v => Finset.Ico ((c v).val : ℤ) ((c v).val + (S : ℤ)))) :
    primeMajorant W b R ((∑ v, apCoeff m p v * x v : ℤ) : ZMod N) =
      if N / 2 + D < (apForm m N p c).val then
        (Nat.totient W : ℝ) / ((W : ℝ) * cChi * Real.log R) *
          (smoothDivisorSum R ((W : ℤ) * (∑ v, apCoeff m p v * x v) +
            ((b : ℤ) - (W : ℤ) * ((N : ℤ) *
              ((∑ v, apCoeff m p v * ((c v).val : ℤ)) / (N : ℤ)))))) ^ 2
      else 1 := by
  obtain ⟨y₀, hy₀⟩ : ∃ y : ℤ, y = ∑ v, apCoeff m p v * ((c v).val : ℤ) := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ z : ℤ, z = ∑ v, apCoeff m p v * x v := ⟨_, rfl⟩
  rw [← hy₀, ← hψ]
  obtain ⟨q, hq⟩ : ∃ q : ℤ, q = y₀ / (N : ℤ) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℤ, r = y₀ % (N : ℤ) := ⟨_, rfl⟩
  rw [← hq]
  have hyr : y₀ = r + N * q := by rw [hr, hq, Int.emod_add_mul_ediv]
  have hcy : apForm m N p c = (y₀ : ZMod N) := by
    rw [hy₀]
    simp only [apForm]
    push_cast
    simp
  have hv : ((apForm m N p c).val : ℤ) = r := by rw [hcy, ZMod.val_intCast, hr]
  have hδ : |ψ - y₀| ≤ D := by
    have hx' := Fintype.mem_piFinset.mp hx
    have e1 : ψ - y₀ = ∑ v, apCoeff m p v * (x v - (c v).val) := by
      rw [hψ, hy₀, ← Finset.sum_sub_distrib]
      simp only [mul_sub]
    rw [e1]
    calc |∑ v, apCoeff m p v * (x v - (c v).val)| ≤ ∑ v, |apCoeff m p v| * S := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
          rw [abs_mul]
          have := Finset.mem_Ico.mp (hx' v)
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      _ = (∑ v, |apCoeff m p v|) * S := by rw [Finset.sum_mul]
      _ ≤ ((m + 1) ^ 2 : ℕ) * S :=
          mul_le_mul_of_nonneg_right (sum_abs_apCoeff_le p) (by positivity)
      _ ≤ D := by exact_mod_cast hD
  have hδ' := abs_le.mp hδ
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  simp only [goodVal] at hg
  have h0 : 0 ≤ r + (ψ - y₀) := by omega
  have h1 : r + (ψ - y₀) < N := by omega
  have hval : (((ψ : ZMod N)).val : ℤ) = r + (ψ - y₀) := by
    rw [ZMod.val_intCast]
    calc ψ % (N : ℤ) = (r + (ψ - y₀) + N * q) % N := by congr 1; linarith
      _ = r + (ψ - y₀) := by rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  unfold primeMajorant
  by_cases hup : N / 2 + D < (apForm m N p c).val
  · rw [ite_eq_left hup, ite_eq_left (show N / 2 < ((ψ : ZMod N)).val by omega)]
    congr 3
    rw [hval, show r = y₀ - N * q by linarith]
    ring
  · rw [ite_eq_right hup, ite_eq_right (show ¬ N / 2 < ((ψ : ZMod N)).val by omega)]

/-- The core estimate of Proposition 8.4 for one choice `e` of vertices, at fixed `W`, `b`, `R`
and box side `S`, given the linear forms estimate on all boxes of side `S`. -/
private theorem main_bound (m : ℕ) {N : ℕ} [NeZero N] (W b : ℕ) (hW : 0 < W)
    (hb : Nat.Coprime b W) {R : ℝ} (hR1 : 1 < R) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) {S : ℕ} (hS : 0 < S)
    (hsub : ∀ U : Finset (Pt m), ∀ β : Pt m → ℤ, (∀ p, Nat.Coprime (β p).natAbs W) →
      ∀ a : Var m → ℤ, |boxAvg m W R U β a S - 1| ≤ ε₁)
    (e : Fin (m + 2) → (Fin (m + 1) → Bool) → Bool) :
    |(𝔼 x : (∀ _ : Fin (m + 2), Bool → ZMod N), ∏ j : Fin (m + 2), ∏ ω : Fin (m + 1) → Bool,
        if e j ω then RelativeSzemeredi.apHypergraph (m := m) (primeMajorant W b R) j
          (fun i => x (j.succAbove i) (ω i)) else 1) - 1| ≤
      ε₁ + ((1 + R ^ 3 / cChi) ^ Fintype.card (Pt m) + 1) *
        ((Fintype.card (Pt m) : ℝ) * (4 * (((m + 1) ^ 2 * S : ℕ) : ℝ)) / N) := by
  classical
  set A : Finset (Pt m) := Finset.univ.filter fun p => e p.1 p.2 = true with hA
  set M : ℝ := 1 + R ^ 3 / cChi with hM
  set D : ℕ := (m + 1) ^ 2 * S with hD
  set K : ℕ := Fintype.card (Pt m) with hK
  set Φ : (Var m → ZMod N) → ℝ := fun y => ∏ p ∈ A, primeMajorant W b R (apForm m N p y)
    with hΦ
  have hc := cChi_pos
  have hM1 : 1 ≤ M := by
    have : 0 ≤ R ^ 3 / cChi := div_nonneg (by positivity) hc.le
    linarith
  have hν0 : ∀ n : ZMod N, 0 ≤ primeMajorant W b R n := primeMajorant_nonneg W b hR1
  have hνM : ∀ n : ZMod N, primeMajorant W b R n ≤ M := primeMajorant_le W b hW hR1
  have h1 : (𝔼 x : (∀ _ : Fin (m + 2), Bool → ZMod N), ∏ j : Fin (m + 2),
      ∏ ω : Fin (m + 1) → Bool,
        if e j ω then RelativeSzemeredi.apHypergraph (m := m) (primeMajorant W b R) j
          (fun i => x (j.succAbove i) (ω i)) else 1) = 𝔼 y : Var m → ZMod N, Φ y := by
    refine Fintype.expect_equiv (Equiv.curry (Fin (m + 2)) Bool (ZMod N)).symm _ _ fun x => ?_
    simp only [hΦ, hA, Finset.prod_filter]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun ω _ => ?_
    split_ifs
    · simp only [RelativeSzemeredi.apHypergraph, RelativeSzemeredi.apLinearForm, apForm,
        apCoeff_sum]
      rfl
    · rfl
  have h2 := expect_eq_expect_box Φ hS
  set T₀ : Finset (ZMod N) := Finset.univ.filter fun n : ZMod N => ¬ goodVal N D n.val
    with hT₀
  set avg : (Var m → ZMod N) → ℝ := fun c => (∑ x ∈ Fintype.piFinset
    (fun v => Finset.Ico ((c v).val : ℤ) ((c v).val + (S : ℤ))), Φ (fun v => (x v : ZMod N))) /
      (S : ℝ) ^ Fintype.card (Var m) with havg
  have hSpos : (0 : ℝ) < (S : ℝ) ^ Fintype.card (Var m) := by positivity
  have hMK0 : 0 ≤ M ^ K + 1 := by positivity
  have h3 : ∀ c, |avg c - 1| ≤
      ε₁ + (M ^ K + 1) * ∑ p ∈ A, (if apForm m N p c ∈ T₀ then (1 : ℝ) else 0) := by
    intro c
    have hsum0 : 0 ≤ ∑ p ∈ A, (if apForm m N p c ∈ T₀ then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
    by_cases hgood : ∀ p ∈ A, goodVal N D (apForm m N p c).val
    · set U := A.filter fun p => N / 2 + D < (apForm m N p c).val with hU
      set β : Pt m → ℤ := fun p => (b : ℤ) - (W : ℤ) * ((N : ℤ) *
        ((∑ v, apCoeff m p v * ((c v).val : ℤ)) / (N : ℤ))) with hβ
      have hβc : ∀ p, Nat.Coprime (β p).natAbs W := fun p => coprime_shift hb _
      have heq : avg c = boxAvg m W R U β (fun v => ((c v).val : ℤ)) S := by
        simp only [havg, boxAvg]
        congr 1
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [hΦ, hU]
        rw [Finset.prod_filter (fun p => N / 2 + D < (apForm m N p c).val)]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [show apForm m N p (fun v => ((x v : ℤ) : ZMod N)) =
          ((∑ v, apCoeff m p v * x v : ℤ) : ZMod N) by simp only [apForm]; push_cast; rfl]
        exact primeMajorant_good W b R p c S D le_rfl (hgood p hp) x hx
      rw [heq]
      have := hsub U β hβc (fun v => ((c v).val : ℤ))
      nlinarith
    · obtain ⟨p, hp⟩ := not_forall.mp hgood
      obtain ⟨hpA, hpG⟩ := not_imp.mp hp
      have hone : 1 ≤ ∑ p ∈ A, (if apForm m N p c ∈ T₀ then (1 : ℝ) else 0) := by
        have hT : apForm m N p c ∈ T₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpG⟩
        calc (1 : ℝ) = (if apForm m N p c ∈ T₀ then (1 : ℝ) else 0) := (ite_eq_left hT).symm
          _ ≤ ∑ p ∈ A, (if apForm m N p c ∈ T₀ then (1 : ℝ) else 0) :=
            Finset.single_le_sum (f := fun p => if apForm m N p c ∈ T₀ then (1 : ℝ) else 0)
              (fun p _ => by split_ifs <;> norm_num) hpA
      have hΦ0 : ∀ y, 0 ≤ Φ y := fun y => Finset.prod_nonneg fun p _ => hν0 _
      have hΦM : ∀ y, Φ y ≤ M ^ K := fun y => by
        calc Φ y ≤ ∏ _p ∈ A, M := Finset.prod_le_prod₀ (fun p _ => hν0 _) (fun p _ => hνM _)
          _ = M ^ A.card := Finset.prod_const M
          _ ≤ M ^ K := pow_le_pow_right₀ hM1 (Finset.card_le_univ A)
      have havg0 : 0 ≤ avg c := div_nonneg (Finset.sum_nonneg fun x _ => hΦ0 _) hSpos.le
      have havgM : avg c ≤ M ^ K := by
        simp only [havg]
        rw [div_le_iff₀ hSpos]
        calc (∑ x ∈ Fintype.piFinset (fun v => Finset.Ico ((c v).val : ℤ) ((c v).val + (S : ℤ))),
              Φ (fun v => (x v : ZMod N)))
            ≤ ∑ x ∈ Fintype.piFinset (fun v => Finset.Ico ((c v).val : ℤ) ((c v).val + (S : ℤ))),
              M ^ K := Finset.sum_le_sum fun x _ => hΦM _
          _ = M ^ K * (S : ℝ) ^ Fintype.card (Var m) := by
              rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
              simp [mul_comm]
      have : |avg c - 1| ≤ M ^ K + 1 := by
        rw [abs_le]
        constructor <;> linarith
      nlinarith
  have hI : ∀ p, 𝔼 c : Var m → ZMod N, (if apForm m N p c ∈ T₀ then (1 : ℝ) else 0) =
      (T₀.card : ℝ) / N := by
    intro p
    have := expect_apForm (N := N) p (fun n => if n ∈ T₀ then (1 : ℝ) else 0)
    rw [this, Finset.expect_eq_sum_div_card, Finset.sum_boole]
    simp [ZMod.card]
  have h4 : 𝔼 c : Var m → ZMod N,
      (ε₁ + (M ^ K + 1) * ∑ p ∈ A, (if apForm m N p c ∈ T₀ then (1 : ℝ) else 0)) =
        ε₁ + (M ^ K + 1) * (A.card * ((T₀.card : ℝ) / N)) := by
    rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
      Finset.expect_sum_comm]
    simp_rw [hI]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hT : (T₀.card : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast card_bad_le N D
  have hAK : (A.card : ℝ) ≤ K := by exact_mod_cast Finset.card_le_univ A
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [h1, h2]
  calc |(𝔼 c : Var m → ZMod N, avg c) - 1| = |𝔼 c : Var m → ZMod N, (avg c - 1)| := by
        rw [Finset.expect_sub_distrib, Fintype.expect_const]
    _ ≤ 𝔼 c : Var m → ZMod N, |avg c - 1| := Finset.abs_expect_le _ _
    _ ≤ 𝔼 c : Var m → ZMod N,
          (ε₁ + (M ^ K + 1) * ∑ p ∈ A, (if apForm m N p c ∈ T₀ then (1 : ℝ) else 0)) :=
        Finset.expect_le_expect fun c _ => h3 c
    _ = ε₁ + (M ^ K + 1) * (A.card * ((T₀.card : ℝ) / N)) := h4
    _ ≤ ε₁ + (M ^ K + 1) * ((K : ℝ) * (4 * (D : ℝ)) / N) := by
        gcongr
        rw [mul_div_assoc']
        gcongr

/-! ### Proposition 8.4 -/

/-- **Proposition 8.4, finite-error quantitative variant** (Conlon–Fox–Zhao, Sections 8–9;
Green–Tao 2008). For every `m` and every error `η > 0` there is `w₀` such that for every
`w ≥ w₀` there is `N₀` such that for every `N ≥ N₀` and every shift `b` with
`Nat.Coprime b (primorial w)`, the majorant `primeMajorant (primorial w) b R` with truncation
level `R = N ^ majorantExponent m` satisfies the `(m + 2)`-linear forms condition with error `η`.
The thresholds are nested: `w₀` depends on `m` and `η`, and `N₀` on `m`, `η` and `w`. -/
public theorem primeMajorant_linear_forms (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ b : ℕ, Nat.Coprime b (primorial w) →
        RelativeSzemeredi.IsArithLinearFormsPseudorandom (m := m) (N := N)
          (primeMajorant (primorial w) b ((N : ℝ) ^ majorantExponent m)) η := by
  classical
  obtain ⟨w₀, hw₀⟩ := subset_estimate m (η / 2) (by positivity)
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨R₀, hR₀e, hR₀⟩ := hw₀ w hw
  have hc := cChi_pos
  set K : ℕ := Fintype.card (Pt m) with hK
  have hKeq : K = (m + 2) * 2 ^ (m + 1) := by
    simp [hK, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  set B : ℝ := (1 + cChi⁻¹) ^ K with hB
  set C : ℝ := 16 * K * ((m + 1) ^ 2 : ℕ) * B with hC
  set Rb : ℝ := max R₀ (2 * C / η + 1) with hRb
  set P : ℕ := 2 * (10 * ((m + 2) * 2 ^ (m + 1)) + 1) with hP
  refine ⟨⌈Rb ^ P⌉₊, fun N _ hN b hb => ?_⟩
  have he1 : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  have hRb1 : 1 < Rb := lt_of_lt_of_le (lt_of_lt_of_le he1 hR₀e) (le_max_left _ _)
  have hγ0 : 0 < majorantExponent m := majorantExponent_pos m
  have hγP : (P : ℝ) * majorantExponent m = 1 := by
    rw [majorantExponent, hP]
    push_cast
    field_simp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set R := (N : ℝ) ^ majorantExponent m with hRdef
  have hNR : (N : ℝ) = R ^ P := by
    rw [hRdef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, mul_comm, hγP, Real.rpow_one]
  have hRbR : Rb ≤ R := by
    have h1 : Rb ^ P ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h2 : (Rb ^ P) ^ majorantExponent m ≤ (N : ℝ) ^ majorantExponent m :=
      Real.rpow_le_rpow (by positivity) h1 hγ0.le
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), hγP, Real.rpow_one] at h2
  have hR1 : 1 < R := lt_of_lt_of_le hRb1 hRbR
  have hR0 : R₀ ≤ R := le_trans (le_max_left _ _) hRbR
  have hRC : 2 * C / η + 1 ≤ R := le_trans (le_max_right _ _) hRbR
  set S : ℕ := ⌈R ^ (10 * K + 1)⌉₊ with hSdef
  have hS1 : R ^ (10 * K + 1) ≤ (S : ℝ) := Nat.le_ceil _
  have hRK1 : 1 ≤ R ^ (10 * K + 1) := one_le_pow₀ hR1.le
  have hS2 : (S : ℝ) ≤ 2 * R ^ (10 * K + 1) := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ R ^ (10 * K + 1))
    linarith
  have hSpos : 0 < S := by
    have : (0 : ℝ) < S := by linarith
    exact_mod_cast this
  have hsub : ∀ U : Finset (Pt m), ∀ β : Pt m → ℤ,
      (∀ p, Nat.Coprime (β p).natAbs (primorial w)) →
      ∀ a : Var m → ℤ, |boxAvg m (primorial w) R U β a S - 1| ≤ η / 2 := by
    intro U β hβ a
    refine hR₀ R hR0 U β hβ a S (le_trans ?_ hS1)
    have := Finset.card_le_univ U
    exact pow_le_pow_right₀ hR1.le (by omega)
  unfold RelativeSzemeredi.IsArithLinearFormsPseudorandom
    RelativeSimplexCounting.IsLinearFormsPseudorandom
  refine ⟨fun j y => primeMajorant_nonneg _ _ hR1 _, fun e => ?_⟩
  refine (main_bound m (primorial w) b (primorial_pos w) hb hR1 (by positivity) hSpos hsub
    e).trans ?_
  -- the final arithmetic: the bad corners contribute `O(1 / R)`
  have hB1 : 1 ≤ B := one_le_pow₀ (by have := inv_pos.mpr hc; linarith)
  have hRpow : ∀ k : ℕ, 0 < R ^ k := fun k => pow_pos (by linarith) k
  have hMK : (1 + R ^ 3 / cChi) ^ K + 1 ≤ 2 * B * R ^ (3 * K) := by
    have h3 : 1 ≤ R ^ 3 := one_le_pow₀ hR1.le
    have hM : 1 + R ^ 3 / cChi ≤ (1 + cChi⁻¹) * R ^ 3 := by
      rw [div_eq_mul_inv]
      nlinarith [inv_pos.mpr hc]
    have h1 : (1 + R ^ 3 / cChi) ^ K ≤ B * R ^ (3 * K) := by
      calc (1 + R ^ 3 / cChi) ^ K ≤ ((1 + cChi⁻¹) * R ^ 3) ^ K :=
            pow_le_pow_left₀ (by have : 0 ≤ R ^ 3 / cChi := div_nonneg (by positivity) hc.le
                                 linarith) hM K
        _ = B * R ^ (3 * K) := by rw [mul_pow, ← pow_mul]
    have h2 : 1 ≤ B * R ^ (3 * K) := one_le_mul_of_one_le_of_one_le hB1 (one_le_pow₀ hR1.le)
    linarith
  have hfrac : (K : ℝ) * (4 * (((m + 1) ^ 2 * S : ℕ) : ℝ)) / N ≤
      8 * K * ((m + 1) ^ 2 : ℕ) / R ^ (10 * K + 1) := by
    have hPK : P = (10 * K + 1) + (10 * K + 1) := by rw [hKeq, hP]; ring
    rw [hNR, hPK, pow_add, div_le_div_iff₀ (by positivity) (hRpow _)]
    push_cast
    have hL2 : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hS2 (mul_nonneg hK0 hL2)
    nlinarith [hRpow (10 * K + 1)]
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (by linarith)
  have hfin : C / R ≤ η / 2 := by
    rw [div_le_iff₀ (by linarith)]
    have h5 : η / 2 * (2 * C / η + 1) = C + η / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hRC (by positivity : (0 : ℝ) ≤ η / 2)]
  calc η / 2 + ((1 + R ^ 3 / cChi) ^ K + 1) * ((K : ℝ) * (4 * (((m + 1) ^ 2 * S : ℕ) : ℝ)) / N)
      ≤ η / 2 + (2 * B * R ^ (3 * K)) * (8 * K * ((m + 1) ^ 2 : ℕ) / R ^ (10 * K + 1)) :=
        (add_le_add_iff_left _).mpr (mul_le_mul hMK hfrac (by positivity)
          (by nlinarith [hB1, hRpow (3 * K)]))
    _ = η / 2 + C * (R ^ (3 * K) / R ^ (10 * K + 1)) := by rw [hC]; ring
    _ ≤ η / 2 + C * (1 / R) := by
        refine (add_le_add_iff_left _).mpr (mul_le_mul_of_nonneg_left ?_ hC0)
        rw [div_le_div_iff₀ (hRpow _) (by linarith), one_mul, ← pow_succ]
        exact pow_le_pow_right₀ hR1.le (by omega)
    _ ≤ η := by
        rw [mul_one_div]
        linarith

/-! ### Proposition 8.1 -/

/-- **Proposition 8.1, finite-error quantitative variant** (Conlon–Fox–Zhao, Sections 8–9;
Green–Tao 2008). For every `m` and every error `η > 0` there is `w₀` such that for every
`w ≥ w₀` there is `N₀` such that for every `N ≥ N₀` and every shift `b` with `b ≤ primorial w` and
`Nat.Coprime b (primorial w)`, writing `W = primorial w` and `R = N ^ majorantExponent m`:
`primeMajorant W b R` satisfies the `(m + 2)`-linear forms condition with error `η`, and it
dominates `majorantScale m * φ(W) / W * log (W n + b)` at every `n` with `N / 2 < n.val` and
`W n + b` prime. The thresholds are nested: `w₀` depends on `m` and `η`, and `N₀` on `m`, `η`
and `w`. -/
public theorem exists_prime_majorant (m : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ w₀ : ℕ, ∀ w ≥ w₀, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ b : ℕ, b ≤ primorial w → Nat.Coprime b (primorial w) →
        let W := primorial w
        let R := (N : ℝ) ^ majorantExponent m
        RelativeSzemeredi.IsArithLinearFormsPseudorandom (m := m) (N := N)
          (primeMajorant W b R) η ∧
        ∀ n : ZMod N, N / 2 < n.val → (W * n.val + b).Prime →
          majorantScale m * ((Nat.totient W : ℝ) / (W : ℝ)) * Real.log ((W * n.val + b : ℕ) : ℝ) ≤
            primeMajorant W b R n := by
  obtain ⟨w₀, hw₀⟩ := primeMajorant_linear_forms m η hη
  refine ⟨w₀, fun w hw => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hw₀ w hw
  refine ⟨max N₁ (max (primorial w) 4), fun N _ hN b hbW hb => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNW : primorial w ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  intro W R
  refine ⟨hN₁ N hN1 b hb, fun n hn hp => ?_⟩
  have hc := cChi_pos
  have hγ0 : 0 < majorantExponent m := majorantExponent_pos m
  have hγle : majorantExponent m ≤ 1 / 2 := by
    unfold majorantExponent
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : 2 ≤ 2 * (10 * ((m + 2) * 2 ^ (m + 1)) + 1) := by omega
    exact_mod_cast this
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hR1 : 1 < R := Real.one_lt_rpow hN1r hγ0
  have hRsq : R ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1r.le hγle
  have hsqrt : Real.sqrt N ≤ (N : ℝ) / 2 := by
    have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN4
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    · nlinarith
  have hnval : (N : ℝ) / 2 < (n.val : ℝ) := by
    have : N < 2 * n.val := by omega
    have : (N : ℝ) < 2 * (n.val : ℝ) := by exact_mod_cast this
    linarith
  have hWpos : 0 < W := primorial_pos w
  have hpn : (n.val : ℝ) ≤ ((W * n.val + b : ℕ) : ℝ) := by
    have : n.val ≤ W * n.val + b := by nlinarith
    exact_mod_cast this
  have hRp : R < ((W * n.val + b : ℕ) : ℝ) := by linarith
  have hΛ := smoothDivisorSum_of_prime hR1 hp hRp
  have hlogR0 : 0 < Real.log R := Real.log_pos hR1
  have hWr : (0 : ℝ) < W := by exact_mod_cast hWpos
  have hval : primeMajorant W b R n = (Nat.totient W : ℝ) / ((W : ℝ) * cChi) * Real.log R := by
    unfold primeMajorant
    rw [ite_eq_left hn]
    have : ((W : ℤ) * (n.val : ℤ) + (b : ℤ)) = ((W * n.val + b : ℕ) : ℤ) := by push_cast; ring
    rw [this, hΛ]
    field_simp
  have hlogR : Real.log R = majorantExponent m * Real.log N := Real.log_rpow hNpos _
  have hpN : ((W * n.val + b : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : n.val + 1 ≤ N := ZMod.val_lt n
    have : W * n.val + b ≤ N * N := by
      calc W * n.val + b ≤ W * n.val + W := by omega
        _ = W * (n.val + 1) := by ring
        _ ≤ N * N := Nat.mul_le_mul hNW h1
    rw [sq]
    exact_mod_cast this
  have hlogp : Real.log ((W * n.val + b : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have hp0 : (0 : ℝ) < ((W * n.val + b : ℕ) : ℝ) := by exact_mod_cast hp.pos
    calc Real.log ((W * n.val + b : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log hp0 hpN
      _ = 2 * Real.log N := by rw [Real.log_pow]; norm_num
  rw [hval, hlogR]
  unfold majorantScale
  have hφ : (0 : ℝ) ≤ (Nat.totient W : ℝ) := Nat.cast_nonneg _
  calc majorantExponent m / (2 * cChi) * ((Nat.totient W : ℝ) / W) *
        Real.log ((W * n.val + b : ℕ) : ℝ)
      ≤ majorantExponent m / (2 * cChi) * ((Nat.totient W : ℝ) / W) * (2 * Real.log N) :=
        mul_le_mul_of_nonneg_left hlogp
          (mul_nonneg (div_nonneg hγ0.le (by linarith)) (div_nonneg hφ hWr.le))
    _ = (Nat.totient W : ℝ) / ((W : ℝ) * cChi) * (majorantExponent m * Real.log N) := by
        field_simp

end

end MathlibExt.NumberTheory.GreenTao
