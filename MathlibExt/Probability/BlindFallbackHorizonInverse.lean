/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Bounded rejection scans with an unknown fallback law

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §2.3.3, rejection of witness pairs, pp. 29–30. Vadhan
samples independent proposals and tests witnesses. The blind finite-horizon inverse and separation
of accepted and rejected masses are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.BlindFallbackHorizonInverse
open Finset

/-- **Output law with a bounded number of optional independent proposals.** At zero
trials use the fallback law. Otherwise output the accepted proposal when the first trial
succeeds; on rejection continue with one fewer trial. The accepted vector contains raw
masses, not the masses renormalized by total acceptance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §2.3.3, rejection of witness pairs, pp. 29–30. Vadhan
samples proposals and checks witnesses. The finite-horizon fallback recurrence is defined here.
-/
def output {I : Type*} (F A : I → ℝ) (r : ℝ) : ℕ → I → ℝ
  | 0 => F
  | n+1 => fun i ↦ A i+r*output F A r n i

/-- **Three blind horizons separate rejection frequency from accepted label masses.**
Use independent trials with fixed accepted masses and rejection probability, and an unknown
fallback law. Observe the output with zero, one and two optional trials. If either of the
first two histograms differs at a named label from the other, the three histograms determine
the fallback, rejection rate and every accepted mass. A positive normalized proposal can
realize these observations exactly when it dominates the recovered nonnegative accepted
masses pointwise, with its label-specific efficiencies then fixed. In the stationary case
all horizons are identical precisely when the accepted vector is a multiple of the fallback
with multiplier one minus rejection.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, pp. 24–25; §2.3.3, rejection of witness pairs, pp. 29–30. Vadhan
samples independent candidates and uses witness acceptance. The inverse from blind fallback
horizons and the compatible proposal region are proved here. -/
theorem classify {I : Type*} [Fintype I] (F A : I → ℝ) (r : ℝ) (mass : ∀ i, 0 ≤ A i)
    (total : (∑ i, A i) = 1 - r) :
    let H := output F A r
    (∀ o,H 1 o≠H 0 o → let z := (H 2 o-H 1 o)/(H 1 o-H 0 o); let B := fun i ↦ H 1 i-z*H 0 i
      z=r ∧ B=A ∧ (∀ G C s,(∀ k,k ≤ 2 → output G C s k=H k) → G=F ∧ C=A ∧ s=r) ∧
        ∀ p : I → ℝ,(∀ i,0 < p i) → (∑ i,p i)=1 →
          ((∃ e : I → ℝ,(∀ i,0 ≤ e i ∧ e i ≤ 1) ∧ (∑ i,p i*(1-e i))=z ∧
            ∀ k,output F (fun i ↦ p i*e i) z k=H k) ↔ ∀ i,B i ≤ p i)) ∧
      ((∀ k,H k=F) ↔ ∀ i,A i=(1-r)*F i) := by
  intro H
  constructor
  · intro o ne z B; have nz := sub_ne_zero.mpr ne
    have rr : z=r := by apply (div_eq_iff nz).mpr; dsimp [H,output]; ring
    have accepted : B=A := by funext i; dsimp only [B]; rw [rr]; dsimp [H,output]; ring
    have ident G C s (fit : ∀ k,k ≤ 2 → output G C s k=H k) : G=F ∧ C=A ∧ s=r := by
      have base : G=F := fit 0 (by decide); subst G
      have v := congrFun (fit 1 (by decide)) o
      have w := congrFun (fit 2 (by decide)) o
      change C o+s*F o=H 1 o at v
      change C o+s*(C o+s*F o)=H 2 o at w; rw [v] at w
      have sr : s=r := by
        apply mul_right_cancel₀ nz
        calc s*(H 1 o-H 0 o) = H 2 o-H 1 o := by change s*(H 1 o-F o)=_; linear_combination w-v
             _ = r*(H 1 o-H 0 o) := (div_eq_iff nz).mp rr
      have c : C=A := by
        funext i; have z := congrFun (fit 1 (by decide)) i
        change C i+s*F i=A i+r*F i at z; rw [sr] at z; exact add_right_cancel z
      exact ⟨rfl,c,sr⟩
    refine ⟨rr,accepted,ident,?_⟩; intro p pos norm; rw [accepted,rr]; constructor
    · rintro ⟨e,b,_,all⟩; have eq := (ident F (fun i ↦ p i*e i) r (fun k _ ↦ all k)).2.1
      intro i; rw [← congrFun eq i]; simpa using mul_le_mul_of_nonneg_left (b i).2 (pos i).le
    · intro cap; let e := fun i ↦ A i/p i
      have prod i : p i*e i=A i := by dsimp [e]; field_simp [(pos i).ne']
      refine ⟨e,fun i ↦ ⟨div_nonneg (mass i) (pos i).le,(div_le_one (pos i)).mpr (cap i)⟩,?_,?_⟩
      · simp_rw [mul_sub,mul_one,prod,sum_sub_distrib,norm,total]; ring
      · rw [show (fun i ↦ p i*e i)=A from funext prod]; intro k; rfl
  · constructor
    · intro all i; have eq := congrFun (all 1) i; dsimp [H,output] at eq; linarith only [eq]
    · intro stay k; induction k with
      | zero => rfl
      | succ k ih => funext i; change A i+r*H k i=F i; rw [ih,stay]; ring

end MathlibExt.Probability.BlindFallbackHorizonInverse
