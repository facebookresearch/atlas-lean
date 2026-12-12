/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **Independence of elapsed and remaining time at a renewal inspection.**
Let $p_n$ be the probability of a gap of length $n+1$ with finite mean $m$. At a stationary
inspection, the probability of seeing $i$ slots before the inspected slot and $j$ after it
is $p_{i+j}/m$. The two counts are independent exactly for geometric gaps, including a
constant one-slot gap. Equivalently it suffices to check the adjacent-column identities
$p_{i+1}p_0=p_i p_1$ provided $p_0>0$. A zero probability for a one-slot gap rules out
independence, even if longer gaps in the support are not consecutive.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.4, p. 175 (geometric laws for positive gap lengths).
Proved here: the rank-one inspection criterion and the adjacent-column characterization.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem inspection_age_residual_independence (p : ℕ → ℝ) (nn : ∀ n, 0 ≤ p n)
    (mass : HasSum p 1) (m : ℝ) (hm : 0 < m) :
    let J := fun i j : ℕ => p (i+j)/m
    let rankOne := ∃ a b : ℕ → ℝ,∀ i j,J i j=a i*b j
    let memoryless := ∃ q∈Set.Ico (0:ℝ) 1,∀ n,p n=(1-q)*q^n
    (rankOne ↔ memoryless) ∧ (memoryless ↔ 0<p 0 ∧ ∀ n,p (n+1)*p 0=p n*p 1) := by
  intro J rankOne memoryless
  let C := 0<p 0 ∧ ∀ n,p (n+1)*p 0=p n*p 1
  have necessary : rankOne → C := by
    rintro ⟨a,b,ab⟩; have cross i j : p (i+j)*p 0=p i*p j := by
      have cell i j : p (i+j)=a i*b j*m := (div_eq_iff hm.ne').mp (ab i j)
      calc p (i+j)*p 0 = (a i*b j*m)*(a 0*b 0*m) := by rw [cell i j]; congr 1; exact cell 0 0
           _ = (a i*b 0*m)*(a 0*b j*m) := by ring
           _ = p i*p j := by rw [←cell,←cell]; simp
    refine ⟨lt_of_le_of_ne (nn 0) ?_,fun n => cross n 1⟩
    intro e; have zero n : p n=0 := by have h := cross n n; rw [←e,mul_zero] at h; nlinarith
    have he := mass.unique (show HasSum p 0 from by simpa only [funext zero] using hasSum_zero)
    norm_num at he
  have geom : C → memoryless := by
    rintro ⟨pz,rec⟩; let q := p 1/p 0; have qn : 0≤q := div_nonneg (nn 1) pz.le
    have form n : p n=p 0*q^n := by
      induction n with
      | zero => simp
      | succ n ih => apply (mul_right_cancel₀ pz.ne'); rw [rec,ih,pow_succ]; dsimp only [q]
                     field_simp
    have sm : Summable (fun n : ℕ => q^n) := (summable_mul_left_iff pz.ne').mp
      (by simpa only [←form] using mass.summable)
    have lt : q<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg qn] using
                             summable_geometric_iff_norm_lt_one.mp sm
    have f := (hasSum_geometric_of_lt_one qn lt).mul_left (p 0)
    have total : p 0*(1-q)⁻¹=1 := (show HasSum p _ from by simpa only [←form] using f).unique mass
    have c : p 0=1-q := by field_simp [(sub_pos.mpr lt).ne'] at total; linarith only [total]
    exact ⟨q,⟨qn,lt⟩,fun n => (form n).trans (by rw [c])⟩
  have back : memoryless → rankOne := by
    rintro ⟨q,hq,h⟩; refine ⟨fun i => (1-q)*q^i/m,fun j => q^j,fun i j => ?_⟩
    dsimp only [J]; rw [h,pow_add]; ring
  exact ⟨⟨geom ∘ necessary,back⟩,⟨necessary ∘ back,geom⟩⟩

end InformationTheory
