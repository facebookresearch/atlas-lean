/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identification from the first nominee in random priority order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided tests and repeated trials, pp. 19–23. Vadhan discusses one-sided tests and
independent repeated trials. The priority winner observation and its quantitative parameter
inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PriorityScanNominationInverse
open Finset
variable {I : Type*} [DecidableEq I]

/-- **First-nominee event probability.** In the listed order use independent one-shot
success tests. A success ends the scan; the event requires that its label belong to the
specified set. An empty list or total failure never satisfies the event.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided tests and repeated trials, pp. 19–23. Vadhan repeats randomized tests on
fresh randomness. This first-nominee observation is defined here. -/
noncomputable def hit (S : Finset I) (p : I → ℝ) : List I → ℝ
  | [] => 0
  | i::l => (if i∈S then p i else 0)+(1-p i)*hit S p l

private theorem bounds (S : Finset I) (p : I → ℝ) (a : ℝ) (an : 0 ≤ a)
    (ok : ∀ i, p i ∈ Set.Icc (0 : ℝ) (1 - a)) (l : List I) :
    0≤hit S p l ∧ a^l.length≤1-hit S p l := by
  induction l with
  | nil => simp [hit]
  | cons i l ih =>
    have pn := (ok i).1; have h := (ok i).2; have miss : a≤1-p i := by linarith
    have prod := mul_le_mul miss ih.2 (pow_nonneg an _) (by linarith)
    rw [List.length_cons,pow_succ]; dsimp [hit]; split_ifs <;> constructor <;>
      nlinarith only [prod,pn,mul_nonneg (le_trans an miss) ih.1,an,h]

/-- **Nomination rates identified by an unreported priority scan.** Fix any finite
mixture of permutations of the labels, independent of the nomination outcomes and unchanged
between the two laws. Every key nominates independently with failure probability at least
$a>0$. For the event that the winner is among labels with an increased rate, its gain over
the second law is at least $a^n$ times the sum of those increases. The winner event masses
including their absolute scale hence identify all rates, even if the order was not reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided tests and repeated trials, pp. 19–23. Vadhan treats independent
repetitions of randomized tests. The priority winner model and its quantitative identification
bound are proved here. -/
theorem identify {J : Type*} [Fintype J] (n : ℕ) (ord : J → Equiv.Perm (Fin n))
    (w : J → ℝ) (wn : ∀ j, 0 ≤ w j) (total : (∑ j, w j) = 1) (p q : Fin n → ℝ)
    (a : ℝ) (pos : 0 < a) (small : a ≤ 1)
    (op : ∀ i, p i ∈ Set.Icc (0 : ℝ) (1 - a)) (oq : ∀ i, q i ∈ Set.Icc (0 : ℝ) (1 - a)) :
    let obs := fun S r ↦ ∑ j,w j*hit S r (List.ofFn (ord j))
    let S := univ.filter (fun i ↦ q i<p i)
    a^n*(∑ i ∈ S,(p i-q i))≤obs S p-obs S q ∧ ((∀ T,obs T p=obs T q) ↔ p=q) := by
  classical
  intro obs S
  have bound (p q : Fin n → ℝ) (hp : ∀ i,p i ∈ Set.Icc (0:ℝ) (1-a))
      (hq : ∀ i,q i ∈ Set.Icc (0:ℝ) (1-a)) :
      let T := univ.filter (fun i ↦ q i<p i)
      a^n*(∑ i ∈ T,(p i-q i))≤obs T p-obs T q := by
    intro T; let d := fun i ↦ if i∈T then p i-q i else 0
    have dn i : 0≤d i := by
      dsimp only [d]; split_ifs with h
      · exact sub_nonneg.mpr (mem_filter.mp h).2.le
      · exact le_rfl
    have recBound (l : List (Fin n)) : a^l.length*(l.map d).sum≤hit T p l-hit T q l := by
      induction l with
      | nil => simp [hit]
      | cons i l ih =>
        have miss : a≤1-p i := by linarith [(hp i).2]
        have nn : 0≤(l.map d).sum := List.sum_nonneg fun x hx ↦ by
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; exact dn _
        have aa := mul_le_mul miss ih (mul_nonneg (pow_nonneg pos.le _) nn) (pos.le.trans miss)
        have lo := bounds T q a pos.le hq l
        rw [List.length_cons,List.map_cons,List.sum_cons,pow_succ]; dsimp only [hit]
        by_cases h : i∈T
        · have up := (mem_filter.mp h).2.le; simp only [h,ite_true,d];
          have g := mul_le_mul_of_nonneg_left lo.2 (sub_nonneg.mpr up)
          have k := mul_le_mul_of_nonneg_left small
            (mul_nonneg (pow_nonneg pos.le l.length) (sub_nonneg.mpr up))
          nlinarith only [aa,g,k]
        · have down : p i≤q i := le_of_not_gt (fun e ↦ h (mem_filter.mpr ⟨mem_univ _,e⟩))
          simp only [d,h,ite_false,zero_add]
          nlinarith only [aa,mul_nonneg (sub_nonneg.mpr down) lo.1]
    have each j := recBound (List.ofFn (ord j))
    simp only [List.length_ofFn,List.map_ofFn,List.sum_ofFn] at each
    have perm j : (∑ i,d (ord j i))=∑ i ∈ T,(p i-q i) := by rw [Equiv.sum_comp]; simp [d]
    have fixed j : a^n*(∑ i ∈ T,(p i-q i))≤
        hit T p (List.ofFn (ord j))-hit T q (List.ofFn (ord j)) := by
      simpa only [Function.comp_apply,perm] using each j
    have e := sum_le_sum (s := univ) (fun j _ ↦ mul_le_mul_of_nonneg_left (fixed j) (wn j))
    simpa only [mul_sub,sum_sub_distrib,← sum_mul,total,one_mul,obs] using e
  refine ⟨bound p q op oq,?_⟩; constructor
  · intro eq; have le (f g : Fin n → ℝ) (hf : ∀ i,f i ∈ Set.Icc (0:ℝ) (1-a))
        (hg : ∀ i,g i ∈ Set.Icc (0:ℝ) (1-a)) (same : ∀ T,obs T f=obs T g) i : f i≤g i := by
      by_contra! hi; let T := univ.filter (fun i ↦ g i<f i)
      have h := bound f g hf hg; change _≤obs T f-obs T g at h; rw [same,sub_self] at h
      have gt : 0<(∑ j ∈ T,(f j-g j)) := sum_pos'
        (fun j hj ↦ sub_nonneg.mpr (mem_filter.mp hj).2.le)
        ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,sub_pos.mpr hi⟩
      exact (not_lt_of_ge h) (mul_pos (pow_pos pos _) gt)
    funext i; exact le_antisymm (le p q op oq eq i) (le q p oq op (fun T ↦ (eq T).symm) i)
  · rintro rfl T; rfl

end MathlibExt.Probability.PriorityScanNominationInverse
