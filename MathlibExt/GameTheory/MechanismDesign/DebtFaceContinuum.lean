/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

/-! # Project selection after competitive debt is written -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DebtFaceContinuum
open Set

/-- **Borrower equity and lender receipts from risky debt.** A project succeeds with
probability $q>0$, pays $g(q)/q$ on success and nothing otherwise. At nonnegative face
amount $F$ the lender collects the lesser of face and cash, leaving the nonnegative
residual to the borrower. The two expected cash flows below use the actuarial gross
return $g(q)$; the contractual interpretation uses nonnegative project proceeds.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The project family and limited-liability debt contract are specified here. -/
def cash (g : ℝ → ℝ) (F q : ℝ) := (max 0 (g q - F * q), min (g q) (F * q))

/-- **An entire interval of break-even loans identifies the project technology.**
Fix a strictly positive principal $K$ and an open success-probability interval with
endpoints $0<a<b≤1$. The real gross expected return is differentiable there and
strictly exceeds principal throughout. For every target $p$ in that interval offer
face $K/p$. That loan both breaks even and makes $p$ the unique best project over
the entire interval exactly when $g(p)=K\log p+C$ throughout, for a unique constant $C$.
Thus repayment alone does not select one risk or face amount, even though at every
offer that realizes the continuum the borrower's project choice is unique.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the choice
criterion. The continuum and the converse technology restriction are derived here. -/
theorem technology (a b K : ℝ) (bounds : 0 < a ∧ a < b ∧ b ≤ 1) (loan : 0 < K)
    (g : ℝ → ℝ) (smooth : DifferentiableOn ℝ g (Set.Ioo a b))
    (surplus : ∀ q ∈ Set.Ioo a b, K < g q) :
    (∀ p ∈ Set.Ioo a b, let F := K / p
      0<p ∧ p<1 ∧ (cash g F p).2=K ∧
      ∀ q ∈ Set.Ioo a b, (cash g F q).1≤(cash g F p).1 ∧
        ((cash g F q).1=(cash g F p).1 ↔ q=p)) ↔
      ∃! C : ℝ,∀ p ∈ Set.Ioo a b, g p=K * Real.log p + C := by
  have pos q (hq : q ∈ Set.Ioo a b) := bounds.1.trans hq.1
  have mid : (a + b) / 2 ∈ Set.Ioo a b :=
    ⟨by linarith only [bounds.2.1], by linarith only [bounds.2.1]⟩
  have agree p (hp : p ∈ Set.Ioo a b) : (cash g (K / p) p).1=g p - K := by
    dsimp [cash]; rw [div_mul_cancel₀ _ (pos p hp).ne',
      max_eq_right (sub_nonneg.mpr (surplus p hp).le)]
  constructor
  · intro target
    have slope p (hp : p ∈ Set.Ioo a b) : deriv g p=K / p := by
      have hD := smooth.differentiableAt (isOpen_Ioo.mem_nhds hp)
      have mx : IsLocalMax (fun q => g q - (K / p) * q) p := by
        filter_upwards [isOpen_Ioo.mem_nhds hp] with q hq
        have z := ((target p hp).2.2.2 q hq).1; rw [agree p hp] at z
        rw [div_mul_cancel₀ _ (pos p hp).ne']; exact (le_max_right ..).trans z
      have f := hD.hasDerivAt.sub ((hasDerivAt_id p).const_mul (K / p))
      have eq := f.deriv.symm.trans mx.deriv_eq_zero; linarith only [eq]
    let f := fun p : ℝ => K * Real.log p
    have fd p (hp : p ∈ Set.Ioo a b) : HasDerivAt f (K * p⁻¹) p :=
      (Real.hasDerivAt_log (pos p hp).ne').const_mul K
    have eq : (Set.Ioo a b).EqOn (deriv g) (deriv f) := by
      intro p hp; rw [slope p hp, (fd p hp).deriv, div_eq_mul_inv]
    obtain ⟨C, h⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq isPreconnected_Ioo smooth
      (fun p hp => (fd p hp).differentiableAt.differentiableWithinAt) eq
    refine ⟨C, fun _ hp => h hp, ?_⟩
    intro c hc; have z := h mid; change g _=K * Real.log _ + C at z; linarith only [z, hc _ mid]
  · rintro ⟨C, repr, _⟩ p hp
    have pp := pos p hp; have gp := surplus p hp; refine ⟨pp, hp.2.trans_le bounds.2.2, ?_, ?_⟩
    · dsimp [cash]; rw [div_mul_cancel₀ _ pp.ne', min_eq_right gp.le]
    · intro q hq; by_cases eq : q=p
      · subst q; simp
      · have pq := pos q hq
        have l := Real.log_lt_sub_one_of_pos (div_pos pq pp)
          (fun h => eq (by have := (div_eq_iff pp.ne').1 h; linarith))
        rw [Real.log_div pq.ne' pp.ne'] at l
        have gap : g q - (K / p) * q<g p - K := by
          rw [repr p hp, repr q hq]; have z := mul_lt_mul_of_pos_left l loan
          rw [div_eq_mul_inv] at z ⊢; linarith only [z]
        rw [agree p hp]; have z : (cash g (K / p) q).1<g p - K := max_lt (sub_pos.mpr gp) gap
        exact ⟨z.le, iff_of_false z.ne eq⟩

end MathlibExt.GameTheory.DebtFaceContinuum
