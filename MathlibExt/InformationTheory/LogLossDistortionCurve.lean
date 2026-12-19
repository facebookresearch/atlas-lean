/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset
universe u

private lemma cross_ge {X : Type u} [Fintype X] (p q : X → ℝ) (p0 : ∀ x, 0 ≤ p x)
    (q0 : ∀ x, 0 ≤ q x) (pn : ∑ x, p x = 1) (qn : ∑ x, q x = 1) (ok : ∀ x, q x = 0 → p x = 0) :
    (∑ x, negMulLog (p x)) ≤ ∑ x, -p x*log (q x) := by
  have atom x : p x-q x ≤ -p x*log (q x)-negMulLog (p x) := by
    rcases (q0 x).eq_or_lt with e|e
    · simp [← e,ok x e.symm]
    rcases (p0 x).eq_or_lt with h|h
    · simp [← h,e.le]
    have k := mul_le_mul_of_nonneg_right (self_sub_one_le_mul_log (div_nonneg h.le e.le)) e.le
    rw [sub_mul,div_mul_cancel₀ _ e.ne',one_mul,mul_right_comm,
      div_mul_cancel₀ _ e.ne',log_div h.ne' e.ne'] at k
    simp only [negMulLog_def]; linarith
  have le := sum_le_sum (s := univ) fun x _ => atom x
  rw [sum_sub_distrib,sum_sub_distrib,pn,qn] at le; linarith

/-- **Logarithmic-loss rate–distortion has a linear segment down to zero rate.**
Let $p$ be a strictly positive law on a finite alphabet, $H$ its entropy in nats, and $D$
a nonnegative expected log-loss budget. An experiment with a finite message alphabet has
message weights $w_j$, true posterior laws $r_j$ averaging to $p$, and reported laws $q_j$.
Its information is $H-\sum_j w_jH(r_j)$; its loss is the average of $-\log q_j(x)$ under
$w_jr_j(x)$. Reports must give positive mass to each possible symbol of an active message.
The least feasible information is $\max(0,H-D)$, and some feasible experiment attains it.
Zero-weight messages do not contribute to loss.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.19(b), (V.6), p. 549, for the value $|H-D|^+$ as an
infimum over all reconstructions of one finite source block, without per-letter scaling; the
least value over experiments with finitely many messages, and an experiment attaining it, are
proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem log_loss_distortion_curve {X : Type u} [Fintype X]
    (p : X → ℝ) (pp : ∀ x, 0 < p x) (pn : ∑ x, p x = 1) (d : ℝ) (hd : 0 ≤ d) :
    let H := fun r : X → ℝ => ∑ x, negMulLog (r x)
    let loss := fun r q : X → ℝ => ∑ x, -r x * log (q x)
    let law := fun {T : Type u} [Fintype T] (r : T → ℝ) => (∀ x, 0 ≤ r x) ∧ (∑ x,r x) = 1
    IsLeast {a | ∃ (Y : Type u) (_ : Fintype Y) (w : Y → ℝ) (r q : Y → X → ℝ),
      law w ∧ (∀ y, law (r y)) ∧ (∀ y, law (q y)) ∧ (∀ x, ∑ y,w y * r y x = p x) ∧
      (∀ y, w y ≠ 0 → ∀ x, q y x = 0 → r y x = 0) ∧ (∑ y,w y * loss (r y) (q y)) ≤ d ∧
      a = H p - ∑ y,w y * H (r y)} (max 0 (H p - d)) := by
  classical
  intro H loss law
  have pl : law p := ⟨fun x => (pp x).le,pn⟩
  have self r : loss r r=H r := by simp [loss,H,negMulLog_def]
  have h0 : 0 ≤ H p := sum_nonneg fun x _ => negMulLog_nonneg (pp x).le
    (pn ▸ single_le_sum (s := univ) (fun j _ => (pp j).le) (mem_univ x))
  let e := if H p≤d then 1 else d/H p
  have er : 0 ≤ e ∧ e≤1 ∧ e*H p=min (H p) d := by
    dsimp only [e]; split <;> rename_i h
    · simp [min_eq_left h]
    · have hh : 0<H p := by linarith
      exact ⟨div_nonneg hd hh.le, (div_le_one hh).mpr (le_of_not_ge h),
        (div_mul_cancel₀ _ hh.ne').trans (min_eq_right (le_of_not_ge h)).symm⟩
  -- The witness reveals the source symbol with probability `1 - e` and otherwise reports the prior.
  let w : Option X → ℝ := Option.elim' e (fun x => (1-e)*p x)
  let r : Option X → X → ℝ := Option.elim' p (fun y x => if y=x then 1 else 0)
  have wl : law w := by
    refine ⟨fun y => ?_,?_⟩
    · cases y with
      | none => exact er.1
      | some x => exact mul_nonneg (sub_nonneg.mpr er.2.1) (pp _).le
    · rw [Fintype.sum_option]; dsimp [w]; rw [← mul_sum,pn]; ring
  have rl y : law (r y) := by
    cases y with
    | none => exact pl
    | some x => exact ⟨fun j => by dsimp [r]; split <;> norm_num,by simp [r]⟩
  have marg x : ∑ y,w y*r y x=p x := by rw [Fintype.sum_option]; simp [w,r,mul_ite]; ring
  have ent : (∑ y,w y*H (r y))=min (H p) d := by
    rw [Fintype.sum_option]
    simpa [w,r,H,apply_ite] using er.2.2
  refine ⟨⟨Option X,inferInstance,w,r,r,wl,rl,rl,marg,fun _ _ _ h => h,?_,?_⟩,?_⟩
  · simp_rw [self,ent]; exact min_le_right _ _
  · rw [ent]; rcases le_total (H p) d with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
    · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]
  rintro _ ⟨Y,_,w,r,q,wl,rl,ql,marg,ok,bd,rfl⟩
  have avg : (∑ y,w y*loss (r y) p)=H p := by
    dsimp only [loss]
    simp_rw [mul_sum]
    rw [sum_comm]
    dsimp only [H]
    apply sum_congr rfl
    intro x _
    simp only [neg_mul,mul_neg,← mul_assoc,sum_neg_distrib,← sum_mul,marg,negMulLog_def]
  have le (q : Y → X → ℝ) (ql : ∀ y,law (q y)) (ok : ∀ y,w y≠0 → ∀ x,q y x=0 → r y x=0) :
      (∑ y,w y*H (r y)) ≤ ∑ y,w y*loss (r y) (q y) := by
    apply sum_le_sum; intro y _; by_cases h : w y=0
    · simp [h]
    exact mul_le_mul_of_nonneg_left (cross_ge _ _ (rl y).1 (ql y).1 (rl y).2 (ql y).2 (ok y h))
      (wl.1 y)
  have z := le (fun _ => p) (fun _ => pl) (fun _ _ x h => ((pp x).ne' h).elim)
  rw [avg] at z; exact max_le (sub_nonneg.mpr z) (sub_le_sub_left ((le q ql ok).trans bd) _)

end InformationTheory
