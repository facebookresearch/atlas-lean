/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identifying a bounded observation clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and walk eigenvalues, pp. 37–39. Vadhan describes spectral expansion for
regular walk matrices. The identification half is the uniqueness of polynomial interpolation,
which follows from the root bound for a nonzero one-variable polynomial (Vadhan, §2.1, Lemma 2.4
and the remark after it, p. 14). The ambiguity half, with nonnegative normalized witnesses, is
proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SpectralClockProbeIdentification
open Finset Polynomial

/-- **Clock response.** `response p r` is the value of the real polynomial $p$ at the real
point $r$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and walk eigenvalues, pp. 37–39. Vadhan describes walk eigenvalues for
regular transition matrices. The independent-clock response considered here is a finite
polynomial. -/
noncomputable def response (p : ℝ[X]) (r : ℝ) := p.eval r

/-- **Enough distinct modes identify a bounded clock, and too few allow ambiguity.**
Let the largest possible time be $d$ and include the normalization point one in the
finite set of probe values. Above $d$ distinct probe values all coefficients of clocks
of degree at most $d$ are identified. At most $d$ such values leave two different clocks
of degree at most $d$ with nonnegative coefficients and total mass one that agree on
every probe. No claim that a particular chain realizes the given spectrum is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and walk eigenvalues, pp. 37–39. The source analyzes the spectrum of a
finite walk. The identification half is the uniqueness of polynomial interpolation, which
follows from the root bound for a nonzero one-variable polynomial (Vadhan, §2.1, Lemma 2.4 and
the remark after it, p. 14). The ambiguity half, with nonnegative normalized witnesses, is proved
here. -/
theorem threshold (d : ℕ) (S : Finset ℝ) (one : 1 ∈ S) :
    let clock := fun p : ℝ[X] ↦ p.natDegree ≤ d ∧ (∀ i,0 ≤ p.coeff i) ∧ response p 1=1
    (d < S.card → ∀ p q : ℝ[X],clock p → clock q → (∀ r ∈ S,response p r=response q r) → p=q) ∧
      (S.card ≤ d → ∃ p q : ℝ[X],clock p ∧ clock q ∧ p ≠ q ∧
        ∀ r ∈ S,response p r=response q r) := by
  classical
  intro clock; constructor
  · intro enough p q hp hq eq; exact eq_of_natDegree_lt_card_of_eval_eq' _ _ S eq
      (lt_of_le_of_lt (max_le hp.1 hq.1) enough)
  · intro small
    let Z : ℝ[X] := ∏ r ∈ S,(X-C r)
    have root r (hr : r ∈ S) : Z.eval r=0 := by
      simp only [Z,eval_prod,eval_sub,eval_X,eval_C]; exact prod_eq_zero hr (sub_self r)
    have mon : Z.Monic := monic_prod_of_monic _ _ (fun r _ ↦ monic_X_sub_C r)
    have deg : Z.natDegree=S.card := by
      dsimp [Z]; rw [natDegree_prod _ _ (fun r _ ↦ X_sub_C_ne_zero r)]; simp
    let B : ℝ[X] := ∑ t ∈ range (d+1),monomial t (|Z.coeff t|+1)
    have cr (j : ℕ) : B.coeff j=if j ≤ d then |Z.coeff j|+1 else 0 := by
      dsimp only [B]; rw [finsetSum_coeff]
      simp only [coeff_monomial_apply,sum_ite_eq',mem_range,Nat.lt_succ_iff]
    have bn : B.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr
      (fun j hj ↦ by simp [cr,not_le.mpr hj])
    have mass : 0 < B.eval 1 := by
      dsimp only [B]; simp only [eval_finsetSum,eval_monomial,one_pow,mul_one]
      exact sum_pos (fun i _ ↦ by positivity) ⟨0,mem_range.mpr (by omega)⟩
    let p := C (B.eval 1)⁻¹*B; let q := C (B.eval 1)⁻¹*(B+Z)
    have coeff j : 0 ≤ B.coeff j ∧ 0 ≤ (B+Z).coeff j := by
      rw [coeff_add,cr]; by_cases hj : j ≤ d
      · rw [ite_eq_left hj]
        constructor <;> linarith [abs_nonneg (Z.coeff j),neg_abs_le (Z.coeff j)]
      · rw [ite_eq_right hj,coeff_eq_zero_of_natDegree_lt (by omega : Z.natDegree<j)]; simp
    refine ⟨p,q,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_⟩
    · exact (natDegree_C_mul_le ..).trans bn
    · intro j; rw [show p.coeff j=(B.eval 1)⁻¹*B.coeff j by simp [p]]
      exact mul_nonneg (inv_nonneg.mpr mass.le) (coeff j).1
    · simp [response,p,mass.ne']
    · exact (natDegree_C_mul_le ..).trans ((natDegree_add_le ..).trans (max_le bn (deg ▸ small)))
    · intro j; dsimp only [q]; rw [coeff_C_mul]
      exact mul_nonneg (inv_nonneg.mpr mass.le) (coeff j).2
    · simp [response,q,root 1 one,mass.ne']
    · intro eq; have z : B=B+Z := mul_left_cancel₀ (C_ne_zero.mpr (inv_ne_zero mass.ne')) eq
      exact mon.ne_zero (by linear_combination -z)
    · intro r hr; simp [p,q,response,root r hr]

end MathlibExt.Probability.SpectralClockProbeIdentification
