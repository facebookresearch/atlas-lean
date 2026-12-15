/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Set

/-- **When a floor in the binary log score rewards reporting certainty.**
Let the positive outcome have chance $p\le1/2$. Score a report by the log probability it
assigned to the realized outcome, flooring that probability at $a$ with $0<a\le p$.
The best possible mean score is the larger of the honest score and $p\log a$, the score
of reporting zero. Honesty is optimal exactly when $\log a$ is at most
$\log p+(1-p)\log(1-p)/p$. On a fair coin this says $a\le1/4$, even though both honest
outcome probabilities are one half. No interior report different from the truth can beat
both the truthful and the all-negative forecasts.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 255 (log loss in sequential prediction).
Proved here: the global comparison for a floored score and its fair-coin threshold.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem floored_binary_log_score_frontier (a p : ℝ) (ha : 0 < a) (ap : a ≤ p)
    (pu : p ≤ 1 / 2) :
    let F := fun q : ℝ => p*log (max a q)+(1-p)*log (max a (1-q))
    F 0=p*log a ∧ F p=p*log p+(1-p)*log (1-p) ∧
      IsGreatest (F '' Icc 0 1) (max (F 0) (F p)) ∧
      ((∀ q∈Icc (0:ℝ) 1,F q≤F p) ↔ log a≤log p+(1-p)*log (1-p)/p) ∧
      (p=1/2 → ((∀ q∈Icc (0:ℝ) 1,F q≤F p) ↔ a≤1/4)) := by
  intro F; have pp := ha.trans_le ap; have pc : 0<1-p := by linarith only [pu]
  have au : a<1 := by linarith only [ap,pu]
  have comp : a≤1-p := by linarith only [ap,pu]
  have zero : F 0=p*log a := by simp [F,max_eq_left ha.le,max_eq_right au.le]
  have honest : F p=p*log p+(1-p)*log (1-p) := by simp [F,max_eq_right ap,max_eq_right comp]
  have unity : F 1=(1-p)*log a := by simp [F,max_eq_left ha.le,max_eq_right au.le]
  have order : F 1≤F 0 := by
    rw [unity,zero]
    exact mul_le_mul_of_nonpos_right (by linarith only [pu]) (log_nonpos ha.le au.le)
  have interior q (l : a≤q) (r : a≤1-q) : F q≤F p := by
    have qp := ha.trans_le l; have qm := ha.trans_le r
    have L := log_le_sub_one_of_pos (div_pos qp pp)
    have R := log_le_sub_one_of_pos (div_pos qm pc)
    rw [log_div qp.ne' pp.ne'] at L; rw [log_div qm.ne' pc.ne'] at R
    have z : p*(q/p-1)+(1-p)*((1-q)/(1-p)-1)=0 := by field_simp; ring
    dsimp only [F]; rw [max_eq_right l,max_eq_right r,max_eq_right ap,max_eq_right comp]
    linarith only [z,mul_le_mul_of_nonneg_left L pp.le,mul_le_mul_of_nonneg_left R pc.le]
  have bound q (hq : q∈Icc 0 1) : F q≤max (F 0) (F p) := by
    by_cases l : a≤q
    · by_cases r : a≤1-q
      · exact (interior q l r).trans (le_max_right _ _)
      · apply le_trans _ (order.trans (le_max_left _ _)); rw [unity]; dsimp only [F]
        rw [max_eq_right l,max_eq_left (le_of_not_ge r)]
        linarith only [mul_nonpos_of_nonneg_of_nonpos pp.le (log_nonpos hq.1 hq.2)]
    · apply le_trans _ (le_max_left _ _); rw [zero]; dsimp only [F]
      rw [max_eq_left (le_of_not_ge l)]
      have lm : 0≤max a (1-q) := ha.le.trans (le_max_left _ _)
      have um : max a (1-q)≤1 := max_le au.le (by linarith only [hq.1])
      linarith only [mul_nonpos_of_nonneg_of_nonpos pc.le (log_nonpos lm um)]
  have opt : (∀ q∈Icc (0:ℝ) 1,F q≤F p) ↔ log a≤log p+(1-p)*log (1-p)/p := by
    have e : F 0≤F p ↔ log a≤log p+(1-p)*log (1-p)/p := by
      rw [zero,honest]; constructor
      · intro h; apply le_of_mul_le_mul_left (a:=p) _ pp
        rw [mul_add,mul_div_cancel₀ _ pp.ne']; exact h
      · intro h; have z := mul_le_mul_of_nonneg_left h pp.le
        rwa [mul_add,mul_div_cancel₀ _ pp.ne'] at z
    constructor
    · intro h; exact e.mp (h 0 ⟨le_rfl,zero_le_one⟩)
    · intro h q hq; exact (bound q hq).trans (max_le (e.mpr h) le_rfl)
  refine ⟨zero,honest,⟨?_,?_⟩,opt,?_⟩
  · rcases le_total (F 0) (F p) with h|h
    · rw [max_eq_right h]; exact ⟨p,⟨pp.le,by linarith only [pu]⟩,rfl⟩
    · rw [max_eq_left h]; exact ⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩
  · rintro _ ⟨q,hq,rfl⟩; exact bound q hq
  · intro half; rw [opt,half]; have id : log (1/2)+(1-1/2)*log (1-1/2)/(1/2)=log (1/4:ℝ) := by
      rw [show (1:ℝ)-1/2=1/2 by norm_num,show (1/4:ℝ)=(1/2)^2 by norm_num,log_pow]; ring
    rw [id,log_le_log_iff ha (by norm_num)]

end InformationTheory
