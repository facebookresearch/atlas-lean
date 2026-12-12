/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# Exact calibration of single-winner sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, p. 24; §2.3.3, Algorithm 2.35, pp. 29–30. Vadhan uses independent
sampling and weighted selection of clauses. The singleton-round mechanism and its best odds scale
are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleWinnerOddsCalibration
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Probability of a specified sole nominee.** For a positive scale $t$ give each
independent coin nomination odds $tw_i$. Its chance to be the only nominated index is
its own success probability times the failure probabilities of all other coins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, p. 24; §2.3.3, Algorithm 2.35, pp. 29–30. Vadhan discusses finite
sampling and weighted choices. The independent singleton nomination protocol is specified here.
-/
noncomputable def sole (w : I → ℝ) (t : ℝ) (i : I) :=
  (t*w i/(1+t*w i))*∏ j ∈ univ.erase i,(1+t*w j)⁻¹

omit [Fintype I] [DecidableEq I] in
private theorem prod_gap (S : Finset I) (a : I → ℝ) (u : ℝ) (p : ∀ i, 0 < a i)
    (fac : ∀ i, 0 < 1 + u * a i) : (1+u*(∑ i ∈ S,a i)≤∏ i ∈ S,(1+u*a i)) ∧
      (2≤S.card → u≠0 → 1+u*(∑ i ∈ S,a i)<∏ i ∈ S,(1+u*a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S ni ih =>
    rw [sum_insert ni,prod_insert ni,card_insert_of_notMem ni]
    have ss : 0≤∑ j ∈ S,a j := sum_nonneg fun j _ ↦ (p j).le
    have ge := mul_le_mul_of_nonneg_left ih.1 (fac i).le
    have expand : (1+u*a i)*(1+u*(∑ j ∈ S,a j))=
        1+u*(a i+∑ j ∈ S,a j)+u^2*a i*(∑ j ∈ S,a j) := by ring
    rw [expand] at ge; refine ⟨by nlinarith [mul_nonneg (mul_nonneg (sq_nonneg u) (p i).le) ss],?_⟩
    intro size nz; have st := sum_pos (fun j _ ↦ p j) (card_pos.mp (by omega : 0<S.card))
    nlinarith [mul_pos (mul_pos (sq_pos_of_ne_zero nz) (p i)) st]

/-- **The fastest exact singleton round has one expected nominee.** For at least two
labels with positive target weights, every common positive odds scale gives the same
conditional winner law, proportional to those weights. There is a positive scale at
which the expected number nominated equals one. It strictly maximizes the probability
of acceptance over all other positive scales, so the acceptance optimizer is unique.
The stated comparison concerns one independent round and charges no implementation cost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent sampling, p. 24; §2.3.3, Algorithm 2.35, pp. 29–30. Vadhan samples
independent finite choices and uses weighted selection in counting. The odds calibration and
exact optimum for singleton acceptance are proved here. -/
theorem fastest (w : I → ℝ) (pos : ∀ i, 0 < w i) (size : 2 ≤ Fintype.card I) :
    let P := fun t i ↦ t*w i/(1+t*w i); let A := fun t ↦ ∑ i,sole w t i
    (∀ t,0<t → ∀ i,sole w t i/A t=w i/(∑ j,w j)) ∧
      ∃ t : ℝ,0<t ∧ (∑ i,P t i)=1 ∧ ∀ z : ℝ,0<z → z≠t → A z<A t := by
  classical
  intro P A
  have ne : (univ : Finset I).Nonempty := card_pos.mp (by
    simpa using (show 0<Fintype.card I by omega))
  let W := ∑ i,w i; let D := fun t ↦ ∏ i,(1+t*w i)
  have wp : 0<W := sum_pos (fun i _ ↦ pos i) ne
  have dp t (ht : 0≤t) : 0<D t := prod_pos fun i _ ↦ by positivity [pos i]
  have cell t (ht : 0<t) i : sole w t i=t*w i/D t := by
    have den i : 0<1+t*w i := by positivity [pos i]
    dsimp [sole,D]; rw [prod_inv_distrib,← prod_erase_mul _ _ (mem_univ i)]
    field_simp [(den i).ne', (prod_pos (s := univ.erase i) (fun j _ ↦ den j)).ne']
  have accept t (ht : 0<t) : A t=t*W/D t := by
    dsimp only [A]; simp_rw [cell t ht,← sum_div,← mul_sum]; rfl
  refine ⟨?_,?_⟩
  · intro t ht i; rw [cell t ht,accept t ht]; change _=w i/W
    field_simp [(dp _ ht.le).ne',wp.ne',ht.ne']
  obtain ⟨k,_,least⟩ := exists_min_image univ w ne; let H := (w k)⁻¹
  have hp : 0<H := inv_pos.mpr (pos k)
  let G := fun t ↦ ∑ i,P t i
  have cont : ContinuousOn G (Set.Icc 0 H) := by
    apply continuousOn_finsetSum; intro i _; apply ContinuousOn.div <;> try fun_prop
    intro x hx; positivity [pos i,hx.1]
  have gh : 1≤G H := by
    have half i : (1/2:ℝ)≤P H i := by
      have big : 1≤H*w i := by
        dsimp [H]; rw [inv_mul_eq_div]; exact (one_le_div (pos k)).mpr (least i (mem_univ _))
      dsimp only [P]; rw [le_div_iff₀ (show 0<1+H*w i by linarith)]; linarith
    have s := sum_le_sum (s := univ) (fun i _ ↦ half i); rw [sum_const,nsmul_eq_mul,card_univ] at s
    dsimp [G]; have n : (2:ℝ)≤Fintype.card I := by exact_mod_cast size
    linarith
  have g0 : G 0=0 := by simp [G,P]
  obtain ⟨t,whereT,root⟩ := intermediate_value_Icc hp.le cont
    (show (1:ℝ) ∈ Set.Icc (G 0) (G H) from ⟨by rw [g0]; norm_num,gh⟩)
  have tp : 0<t := lt_of_le_of_ne whereT.1 (by intro z; rw [← z,g0] at root; norm_num at root)
  refine ⟨t,tp,root,?_⟩; intro z zp distinct; let u := z/t-1
  have un : u≠0 := by dsimp [u]; intro e; apply distinct; field_simp [tp.ne'] at e; linarith
  have factor i : 1+u*P t i=(1+z*w i)/(1+t*w i) := by
    dsimp [u,P]; field_simp [tp.ne', (show 0<1+t*w i by positivity [pos i]).ne']; ring
  have mult := (prod_gap univ (P t) u (fun i ↦ div_pos (mul_pos tp (pos i)) (by positivity [pos i]))
    (fun i ↦ by rw [factor]; positivity [pos i])).2 (by simpa using size) un
  change (∑ i,P t i)=1 at root; rw [root,mul_one] at mult; simp_rw [factor] at mult
  rw [prod_div_distrib] at mult; change 1+u<D z/D t at mult
  have diff : z/t<D z/D t := by dsimp [u] at mult; linarith
  rw [div_lt_div_iff₀ tp (dp t tp.le)] at diff
  rw [accept _ zp,accept _ tp,div_lt_div_iff₀ (dp _ zp.le) (dp _ tp.le)]
  nlinarith [mul_pos wp (sub_pos.mpr diff)]

end MathlibExt.Probability.SingleWinnerOddsCalibration
