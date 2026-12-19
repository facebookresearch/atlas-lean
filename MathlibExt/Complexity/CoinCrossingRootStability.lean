/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Finset Set
open scoped BigOperators

private lemma liftWeights {K : ℝ} (pk : 0 < K) {V : Type*} [Fintype V] (w W e : V → ℝ)
    (pe : ∀ i, 0 < e i)
      (bound : ∀ i, w i / K ≤ W i ∧ W i ≤ K * w i) :
      (∑ i,w i*e i)≤K*(∑ i,W i*e i) ∧ (∑ i,W i*e i)≤K*∑ i,w i*e i := by
  simp only [mul_sum]; constructor <;> apply sum_le_sum <;> intro i _
  · rw [←mul_assoc]; apply mul_le_mul_of_nonneg_right _ (pe i).le
    linarith only [(div_le_iff₀ pk).mp (bound i).1]
  · rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (bound i).2 (pe i).le

/-- **Stability of a coin decision with separated favorable and unfavorable counts.**
For independent flips of a common coin, collect the positive and negative payoffs by
success count and include each count's binomial multiplicity in its positive weight.
Suppose both groups are nonempty and every positive count exceeds every negative
count by at least $d>0$. There is exactly one break-even log odds. The log ratio of
the two weighted count responses increases by at least $d$ per unit increase in log
odds. Changing every weight by at most a factor $K\ge1$ in either direction moves a
break-even log odds by at most $2\log(K)/d$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.4, p. 35, asks about evaluating a multilinear extension at
independent bit means. The unique odds crossing and its multiplicative stability bound for
separated count payoffs are proved here. -/
theorem coin_crossing_root_stability {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (u : I → ℕ) (v : J → ℕ) (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (d : ℝ) (pd : 0 < d) (gap : ∀ i j, d + v j ≤ u i) :
    let H := fun (w : I → ℝ) t => ∑ i,w i*exp ((u i:ℝ)*t)
    let L := fun (w : J → ℝ) t => ∑ j,w j*exp ((v j:ℝ)*t)
    let F := fun t => log (H a t)-log (L b t)
    (∀ s t,s≤t → d*(t-s)≤F t-F s) ∧ ∃ s : ℝ,H a s=L b s ∧
      (∀ t,H a t=L b t ↔ t=s) ∧ ∀ (K : ℝ),1≤K → ∀ A B t,
        (∀ i,a i/K≤A i ∧ A i≤K*a i) → (∀ j,b j/K≤B j ∧ B j≤K*b j) →
        H A t=L B t → d*|t-s|≤2*log K := by
  classical
  intro H L F
  have hi t : 0<H a t := sum_pos (fun i _ => mul_pos (ha i) (exp_pos _)) univ_nonempty
  have lo t : 0<L b t := sum_pos (fun i _ => mul_pos (hb i) (exp_pos _)) univ_nonempty
  have grow s t (le : s≤t) : d*(t-s)≤F t-F s := by
    obtain ⟨j,_,mx⟩ := exists_max_image univ (fun j => (v j:ℝ)) univ_nonempty
    let m : ℝ := v j
    have mulExp (x q r : ℝ) : exp (x*q)*exp (x*(r-q))=exp (x*r) := by rw [←exp_add]; congr 1; ring
    have high : H a s*exp ((d+m)*(t-s))≤H a t := by
      dsimp only [H]; rw [sum_mul]; apply sum_le_sum; intro i _
      rw [←mulExp (u i) s t]
      calc
        _ ≤ a i*exp (u i*s)*exp (u i*(t-s)) := by
          exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (gap i j) (sub_nonneg.mpr le)))
            (mul_pos (ha i) (exp_pos _)).le
        _ = _ := by ring
    have low : L b t≤L b s*exp (m*(t-s)) := by
      dsimp only [L]; rw [sum_mul]; apply sum_le_sum; intro i _; rw [←mulExp (v i) s t]
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (mx i (mem_univ _)) (sub_nonneg.mpr le)))
        (mul_pos (hb i) (exp_pos _)).le
    have h := log_le_log (mul_pos (hi _) (exp_pos _)) high
    have z := log_le_log (lo _) low
    rw [log_mul (hi _).ne' (exp_pos _).ne',log_exp] at h
    rw [log_mul (lo _).ne' (exp_pos _).ne',log_exp] at z
    dsimp only [F]; linarith only [h,z]
  have strict : StrictMono F := fun x y lt => by
    linarith only [grow x y lt.le,mul_pos pd (sub_pos.mpr lt)]
  have cont : Continuous F := by
    apply Continuous.sub
    · apply Continuous.log _ (fun x => (hi x).ne'); dsimp [H]; fun_prop
    · apply Continuous.log _ (fun x => (lo x).ne'); dsimp [L]; fun_prop
  let t := (|F 0|+1)/d
  have pt : 0<t := div_pos (by positivity) pd
  have e : t*d=|F 0|+1 := div_mul_cancel₀ _ pd.ne'
  have left : F (-t)≤0 := by linarith only [grow (-t) 0 (by linarith),le_abs_self (F 0),e]
  have right : 0≤F t := by linarith only [grow 0 t pt.le,neg_abs_le (F 0),e]
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (show -t≤t by linarith) cont.continuousOn ⟨left,right⟩
  have eq x : H a x=L b x ↔ F x=0 := by
    dsimp only [F]; rw [sub_eq_zero]; exact (log_injOn_pos.eq_iff (hi _) (lo _)).symm
  refine ⟨grow,s,(eq s).mpr hs,fun x => (eq x).trans ?_,?_⟩
  · rw [←hs]; exact strict.injective.eq_iff
  intro K hk A B x aw bw same
  have pk : 0<K := zero_lt_one.trans_le hk
  have h := liftWeights pk a A (fun i => exp ((u i:ℝ)*x)) (fun i => exp_pos ((u i:ℝ)*x)) aw
  have z := liftWeights pk b B (fun i => exp ((v i:ℝ)*x)) (fun i => exp_pos ((v i:ℝ)*x)) bw
  change H a x≤K*H A x ∧ H A x≤K*H a x at h
  change L b x≤K*L B x ∧ L B x≤K*L b x at z
  have boundlog (y Y : ℝ) (hy : 0<y) (pY : 0<Y) (le : y≤K*(K*Y)) : log y-log Y≤2*log K := by
    have v := log_le_log hy le
    rw [log_mul pk.ne' (mul_pos pk pY).ne',log_mul pk.ne' pY.ne'] at v; linarith only [v]
  rcases le_total x s with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]; have v := boundlog _ _ (lo x) (hi x)
      (z.1.trans (mul_le_mul_of_nonneg_left (same ▸ h.2) pk.le))
    have g := grow x s l; rw [hs] at g; dsimp only [F] at g; linarith only [g,v]
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]; have v := boundlog _ _ (hi x) (lo x)
      (h.1.trans (mul_le_mul_of_nonneg_left (same.symm ▸ z.2) pk.le))
    have g := grow s x l; rw [hs] at g; dsimp only [F] at g; linarith only [g,v]

end MathlibExt.Probability
