/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Fee threshold for restarting a geometric clock with a persistent hidden type.**
At the beginning of each run pay $c\ge0$ and select failure rate $u$ with probability
$w$ or $v$ otherwise, where $0<u<v<1$ and $0<w<1$. Attempts cost one each. After a
cutoff of $k>0$ consecutive failures restart independently; alternatively never restart.
If $M=w/(1-u)+(1-w)/(1-v)$, some finite cutoff is strictly cheaper than never
restarting exactly when $c<1/(1-v)-M$. Above or at this fee every finite cutoff costs
strictly more. Below it the profitable cutoffs are exactly those passing the displayed
power test, hence form a nonempty terminal interval of positive integers.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses independent bits at a shared bias. The
fee transition for restarting a clock with a fresh latent failure rate is proved here. -/
theorem geometric_restart_fee_phase (u v w c : ℝ) (hu : 0 < u) (uv : u < v) (hv : v < 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ c) :
    let A := 1/(1-u); let B := 1/(1-v); let M := w*A+(1-w)*B
    let S := fun k : ℕ => w*u^k+(1-w)*v^k
    let cost := fun k => (c+∑ j∈range k,S j)/(1-S k)
    let fee := B-M
    let bound := (1-w)*(fee-c)/(w*(c+M-A))
    0<fee ∧ (∀ k>0,cost k<c+M ↔ (u/v)^k<bound) ∧
      ((∃ k>0,cost k<c+M) ↔ c<fee) ∧ (fee≤c → ∀ k>0,c+M<cost k) ∧
      (c<fee → ∃ m>0,∀ k>0,(cost k<c+M ↔ m≤k)) := by
  intro A B M S cost fee bound
  have pv := hu.trans uv; have sw := sub_pos.mpr hw.2
  have du := sub_pos.mpr (uv.trans hv); have dv := sub_pos.mpr hv
  have lt : A<B := one_div_lt_one_div_of_lt dv (by linarith only [uv])
  have l : A<M := by dsimp only [M]; nlinarith only [mul_pos sw (sub_pos.mpr lt)]
  have r : M<B := by dsimp only [M]; nlinarith only [mul_pos hw.1 (sub_pos.mpr lt)]
  have coeff : 0<w*(c+M-A) := mul_pos hw.1 (by linarith only [hc,l])
  have ratio := div_pos hu pv; have small : u/v<1 := (div_lt_one pv).mpr uv
  have den k (hk : 0<k) : 0<1-S k := by
    have x := pow_lt_one₀ hu.le (uv.trans hv) hk.ne'; have y := pow_lt_one₀ pv.le hv hk.ne'
    dsimp only [S]; nlinarith only [mul_pos hw.1 (sub_pos.mpr x),mul_pos sw (sub_pos.mpr y)]
  have geom (p : ℝ) (p1 : p<1) k : (∑ j∈range k,p^j)=(1-p^k)/(1-p) :=
    (eq_div_iff (sub_pos.mpr p1).ne').mpr (geom_sum_mul_neg ..)
  have diff k (hk : 0<k) : (cost k-(c+M))*(1-S k)=
      w*(c+M-A)*u^k-(1-w)*(fee-c)*v^k := by
    dsimp only [cost]; rw [sub_mul,div_mul_cancel₀ _ (den k hk).ne']; dsimp only [S]
    rw [sum_add_distrib,←mul_sum,←mul_sum,geom u (uv.trans hv),geom v hv]
    change _=w*(c+M-A)*u^k-(1-w)*(B-M-c)*v^k
    dsimp only [M,A,B]; ring
  have sign k (hk : 0<k) : cost k<c+M ↔ (u/v)^k<bound := by
    dsimp only [bound]; rw [div_pow,div_lt_div_iff₀ (pow_pos pv _) coeff]
    have z := diff k hk
    constructor
    · intro h; have e := mul_neg_of_neg_of_pos (sub_neg.mpr h) (den k hk)
      linarith only [z,e]
    · intro h; apply sub_neg.mp; apply neg_of_mul_neg_left _ (den k hk).le
      linarith only [z,h]
  have cheap (h : c<fee) : ∃ k>0,cost k<c+M := by
    have b : 0<bound := div_pos (mul_pos sw (sub_pos.mpr h)) coeff
    obtain ⟨j,lt⟩ := exists_pow_lt_of_lt_one b small
    refine ⟨j+1,by omega,(sign _ (by omega)).mpr ?_⟩; rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_pos ratio _).le small.le).trans_lt lt
  have bad (h : fee≤c) k (hk : 0<k) : c+M<cost k := by
    have z := diff k hk; have y := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos sw.le (sub_nonpos.mpr h)) (pow_pos pv k).le
    have pos := mul_pos coeff (pow_pos hu k)
    apply sub_pos.mp; apply pos_of_mul_pos_left _ (den k hk).le
    linarith only [z,pos,y]
  refine ⟨sub_pos.mpr r,sign,
    ⟨fun ⟨k,hk,h⟩ => lt_of_not_ge (fun g => (bad g k hk).not_gt h),cheap⟩,bad,?_⟩
  intro h; have ex : ∃ j,0<j ∧ cost j<c+M := cheap h; classical
  let m := Nat.find ex; obtain ⟨pm,cm⟩ := Nat.find_spec ex
  refine ⟨m,pm,fun k hk => ⟨fun x => Nat.find_min' ex ⟨hk,x⟩,fun le => (sign k hk).mpr ?_⟩⟩
  exact (pow_le_pow_of_le_one ratio.le small.le le).trans_lt ((sign _ pm).mp cm)

end MathlibExt.Probability
