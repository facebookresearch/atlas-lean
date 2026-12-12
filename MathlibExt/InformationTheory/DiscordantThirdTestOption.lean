/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **A second binary test can be worth buying solely because it unlocks a third test.**
Start with equal prior odds. Given the true label, the symmetric tests are independent.
Their common strength is $0<d<1$: a test is correct with probability $(1+d)/2$.
Under squared probability loss the
value of one test falls strictly with the absolute posterior imbalance. After one result,
a second agreeing result increases the imbalance, while disagreement restores the prior.
There is a nonempty price interval in which the second test alone is not profitable but
buying it and testing once more only after disagreement strictly improves net risk.
Writing $G(x)$ for the one-test reduction at imbalance $x$ and $w$ for the chance of
disagreement, the upper break-even price is $(G(d)+wG(0))/(1+w)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.6, pp. 661–662 (Bayes estimation of a distribution), and VI.7,
p. 662 (estimating a coin bias under squared loss). Neither poses this sequential purchase
problem.
Proved here: the disagreement-contingent option and its exact break-even test price.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem discordant_third_test_option (d : ℝ) (hd : d ∈ Set.Ioo 0 1) :
    let p := fun x : ℝ => (1+d*x)/2
    let hi := fun x : ℝ => (x+d)/(1+d*x); let lo := fun x : ℝ => (x-d)/(1-d*x)
    let G := fun x : ℝ => p x*((hi x-x)/2)^2+(1-p x)*((lo x-x)/2)^2
    let w := 1-p d; let c := (G d+w*G 0)/(1+w)
    let net := fun price : ℝ => G d-price+p d*max 0 (G (hi d)-price)+w*max 0 (G (lo d)-price)
    (∀ x∈Set.Ico (0:ℝ) 1,G x=d^2*(1-x^2)^2/(4*(1-(d*x)^2))) ∧
      StrictAntiOn G (Set.Ico 0 1) ∧ lo d=0 ∧ G (hi d)<G d ∧ G d<c ∧ c<G 0 ∧
      ∀ price≥G d,(0<net price ↔ price<c) ∧ (net price=0 ↔ price=c) := by
  intro p hi lo G w c net
  have dp := hd.1; have du := hd.2
  have den x (hx : x∈Set.Ico (0:ℝ) 1) : 0<1-d*x := by
    nlinarith only [hx.1,hx.2,mul_nonneg (sub_nonneg.mpr du.le) hx.1]
  have form x (hx : x∈Set.Ico (0:ℝ) 1) : G x=d^2*(1-x^2)^2/(4*(1-(d*x)^2)) := by
    dsimp only [G,hi,lo,p]; have plus : 0<1+d*x := by nlinarith only [mul_nonneg dp.le hx.1]
    rw [show 1-(d*x)^2=(1-d*x)*(1+d*x) by ring]; field_simp [(den _ hx).ne',plus.ne']; ring
  have anti : StrictAntiOn G (Set.Ico 0 1) := by
    intro a ac b bc ab; rw [form _ ac,form _ bc]
    have Ds x (h : x∈Set.Ico (0:ℝ) 1) : 0<1-(d*x)^2 := by
      rw [show 1-(d*x)^2=(1-d*x)*(1+d*x) by ring]
      exact mul_pos (den _ h) (by nlinarith only [mul_nonneg dp.le h.1])
    have ax : 0<1-a^2 := by
      nlinarith only [mul_pos (sub_pos.mpr ac.2) (by linarith only [ac.1] : 0<1+a)]
    have bx : 0<1-b^2 := by
      nlinarith only [mul_pos (sub_pos.mpr bc.2) (by linarith only [bc.1] : 0<1+b)]
    have δ := sub_pos.mpr ((sq_lt_sq₀ ac.1 bc.1).mpr ab)
    have gd : 0<1-d^2 := by
      nlinarith only [mul_pos (sub_pos.mpr du) (by linarith only [dp] : 0<1+d)]
    have dec : (1-b^2)/(1-(d*b)^2)<(1-a^2)/(1-(d*a)^2) := by
      rw [div_lt_div_iff₀ (Ds _ bc) (Ds _ ac)]; nlinarith only [mul_pos δ gd]
    have gain := mul_lt_mul_of_pos_left dec bx
    have more := mul_lt_mul_of_pos_right (show 1-b^2<1-a^2 by linarith only [δ])
      (div_pos ax (Ds a ac))
    convert mul_lt_mul_of_pos_left (gain.trans more) (show 0<d^2/4 by positivity) using 1 <;>
      field_simp [(Ds a ac).ne',(Ds b bc).ne']
  have dd : 0<1-d*d := den d ⟨dp.le,du⟩
  have ld : lo d=0 := by dsimp only [lo]; rw [sub_self,zero_div]
  have dh : d<hi d := by
    dsimp only [hi]; rw [lt_div_iff₀ (by positivity)]; nlinarith only [mul_pos dp dd]
  have hu : hi d<1 := by
    dsimp only [hi]
    rw [div_lt_one (by positivity)]
    nlinarith only [sq_pos_of_neg (sub_neg.mpr du)]
  have after := anti ⟨dp.le,du⟩ ⟨(dp.trans dh).le,hu⟩ dh
  have before := anti ⟨le_rfl,zero_lt_one⟩ ⟨dp.le,du⟩ dp
  have wp : 0<w := by dsimp only [w,p]; linarith only [dd]
  have cp : G d<c := (lt_div_iff₀ (by positivity)).mpr
    (by nlinarith only [mul_lt_mul_of_pos_left before wp])
  have cu : c<G 0 := (div_lt_iff₀ (by positivity)).mpr (by linarith only [before])
  have ce : c*(1+w)=G d+w*G 0 := div_mul_cancel₀ _ (by positivity)
  refine ⟨form,anti,ld,after,cp,cu,?_⟩; intro price lb
  dsimp only [net]; rw [ld,max_eq_left (sub_nonpos.mpr (after.le.trans lb)),mul_zero,add_zero]
  by_cases eq : price≤G 0
  · rw [max_eq_right (sub_nonneg.mpr eq),
      show G d-price+w*(G 0-price)=(1+w)*(c-price) by linarith only [ce]]
    have hp : 0<1+w := by positivity
    constructor
    · constructor
      · intro h; exact sub_pos.mp (pos_of_mul_pos_right h hp.le)
      · exact fun h => mul_pos hp (sub_pos.mpr h)
    · rw [mul_eq_zero,or_iff_right hp.ne',sub_eq_zero,eq_comm]
  · have a := lt_of_not_ge eq; rw [max_eq_left (sub_nonpos.mpr a.le),mul_zero,add_zero]
    constructor <;> constructor <;> intro h <;> linarith only [a,before,cu,h]

end InformationTheory
