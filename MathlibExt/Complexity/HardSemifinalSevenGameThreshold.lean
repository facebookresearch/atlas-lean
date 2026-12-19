/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset

/-- **A best-of-seven final makes it better to meet the strongest team in the semifinal.**
Normalize the second seed's strength to one. There is one stronger team of strength
$b>1$ and two equal weaker teams of strength $0<c<1$. Games are independent and a
team wins in proportion to its strength. The semifinals are single games, but the
final is best of $2n+1$. Write $W_n(t)$ for beating strength $t$ in that series.
The sum below adds two games at a time: only a one-game margin can change the old
majority, giving the binomial increment shown. Playing $b$ in the semifinal yields
$H_n$; playing either weak team yields $E_n$. Uniformly over those four-team fields,
$H_n>E_n$ exactly for $n\ge3$. The same strictly ordered strong/weak strengths shown
below make the weak semifinal preferable for each shorter odd final. The result is
for the second seed's title probability, not the top seed's or the chance of a
particular final pairing.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent game outcomes. The sharp
final-length threshold for the second seed’s opponent choice is proved here. -/
theorem hard_semifinal_seven_game_threshold :
    let W := fun (n : ℕ) (t : ℝ) => 1/(1+t)+(1-t)/(1+t)*
      (∑ j∈range n,((2*j+1).choose j:ℝ)*(t/(1+t)^2)^(j+1))
    let H := fun n b c => W n c/(1+b)
    let E := fun n b c => (b*W n b+c*W n c)/((1+c)*(b+c))
    (∀ n,(∀ b>1,∀ c∈Set.Ioo (0:ℝ) 1,E n b c<H n b c) ↔ 3≤n) ∧
      ∀ n<3,H n (11/10) (3/4)<E n (11/10) (3/4) := by
  intro W H E
  have seven t (pos : 0<t) : (W 3 t-1/(1+t^2))*((1+t)^7*(1+t^2))=
      (1-t)*t^2*(1+8*t-6*t^2+8*t^3+t^4) := by
    have den : 0<1+t := by linarith
    have sq : 0<1+t^2 := by positivity
    dsimp only [W]; norm_num [sum_range_succ,Nat.choose]; field_simp [den.ne',sq.ne']; ring
  have amp (t : ℝ) (pos : 0<t) : 0<t^2*(1+8*t-6*t^2+8*t^3+t^4) := by
    apply mul_pos (sq_pos_of_pos pos)
    nlinarith only [mul_nonneg pos.le (sq_nonneg (1-t)),sq_nonneg t,pow_nonneg pos.le 4]
  have term (t : ℝ) (pos : 0<t) (k : ℕ) : 0≤((2*k+1).choose k:ℝ)*(t/(1+t)^2)^(k+1) := by positivity
  have sample n (many : 3≤n) t (pos : 0<t) :
      (t<1 → 1/(1+t^2)<W n t) ∧ (1<t → W n t<1/(1+t^2)) := by
    have ss := seven t pos; rw [mul_assoc (1-t)] at ss
    have den : 0<(1+t)^7*(1+t^2) := by positivity
    have bs := amp t pos
    have more : (∑ j∈range 3,((2*j+1).choose j:ℝ)*(t/(1+t)^2)^(j+1))≤
        ∑ j∈range n,((2*j+1).choose j:ℝ)*(t/(1+t)^2)^(j+1) :=
      sum_le_sum_of_subset_of_nonneg (range_mono many) (fun j _ _ => term t pos j)
    constructor
    · intro low
      have at3 := sub_pos.mp (pos_of_mul_pos_left (ss ▸ mul_pos (sub_pos.mpr low) bs) den.le)
      exact at3.trans_le (add_le_add_right (mul_le_mul_of_nonneg_left more
        (div_nonneg (sub_nonneg.mpr low.le) (by linarith))) _)
    · intro high
      have neg := mul_neg_of_neg_of_pos (sub_neg.mpr high) bs
      have at3 := sub_neg.mp (neg_of_mul_neg_left (ss ▸ neg) den.le)
      exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonpos_left more
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr high.le) (by linarith))) _) at3
  have short n (hn : n<3) : H n (11/10) (3/4)<E n (11/10) (3/4) := by
    interval_cases n <;> norm_num [H,E,W,sum_range_succ,Nat.choose]
  refine ⟨?_,short⟩; intro n; constructor
  · intro all; by_contra! small
    exact (short n small).not_gt (all (11/10) (by norm_num) (3/4) (by constructor <;> norm_num))
  · intro many b hb c rangeC; have pc := rangeC.1; have uc := rangeC.2; have pb : 0<b := by linarith
    have low := (sample n many c pc).1 uc; have high := (sample n many b pb).2 hb
    have core : b*(1+b)/(1+b^2)<(b+c^2)/(1+c^2) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_pos (sub_pos.mpr hb) (mul_pos (show 0<b-c by linarith) (add_pos pb pc))]
    have gap : b*(1+b)*W n b<(b+c^2)*W n c := by
      calc _<b*(1+b)*(1/(1+b^2)) := mul_lt_mul_of_pos_left high (by positivity)
           _<(b+c^2)*(1/(1+c^2)) := by simpa only [←mul_div_assoc,mul_one] using core
           _<_ := mul_lt_mul_of_pos_left low (by positivity)
    apply (div_lt_div_iff₀ (by positivity : 0<(1+c)*(b+c)) (by positivity : 0<1+b)).mpr
    linarith only [gap]

end MathlibExt.Probability
