/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **The depth of a random occupied slot gives a sharp interval for odd duration mass.**
An interval lasts between two and $2N+2$ slots, for any nonnegative integer $N$. Inspect a
uniformly sampled occupied slot and record its smaller distance to either end, counting the
end slots as depth zero. Scale the successive drops of the depth histogram so they sum to
two. Write these numbers as $c_0,\ldots,c_N$. The possible total mass of odd durations fills
a closed interval starting at zero. Its upper endpoint is $F_N$, where $F_0=0$,
$F_1=\min(c_0,c_1)$, and $F_{i+2}=\min(F_i+c_{i+1},F_{i+1}+c_{i+2})$.
The feasibility test below also allows arbitrary nonnegative, unnormalized readings: $s_i$
is the cumulative mass of the first $i$ odd durations, $e_i$ the mass at duration $2i+2$.
Within these conventions no positivity or strict decrease in the observed histogram is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product sampling. The
duration-depth observation and its odd-mass bounds are derived here. -/
theorem inspected_depth_odd_mass_band (N : ℕ) (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) :
    let F : ℕ → ℝ := fun n => Nat.twoStepInduction 0 (min (c 0) (c 1))
      (fun i a b => min (a+c (i+1)) (b+c (i+2))) n
    let fit := fun (s e : ℕ → ℝ) => s 0=0 ∧ (∀ i<N,s i≤s (i+1)) ∧
      ∀ i≤N,0≤e i ∧ 2*e i+s (min N (i+1))-s (i-1)=c i
    ∀ t : ℝ,(∃ s e,fit s e ∧ s N=t) ↔ 0≤t ∧ t≤F N := by
  intro F fit
  have start : F 0=0 := rfl
  have one : F 1=min (c 0) (c 1) := rfl
  have step i : F (i+2)=min (F i+c (i+1)) (F (i+1)+c (i+2)) := rfl
  have increment i : F (i+1)≤F i+c (i+1) := by
    cases i with
    | zero => rw [start,one,zero_add]; exact min_le_right ..
    | succ n => exact min_le_right ..
  have mono : Monotone F := monotone_nat_of_le_succ fun i => by
    cases i with
    | zero => rw [start,one]; exact le_min (hc _) (hc _)
    | succ n => rw [step]; exact le_min (increment n) (le_add_of_nonneg_right (hc _))
  have bound i : F (min N (i+1))≤F (i-1)+c i := by
    apply (mono (min_le_right ..)).trans
    cases i with
    | zero => rw [start,one,zero_add]; exact min_le_left ..
    | succ n => exact min_le_left ..
  intro t; constructor
  · rintro ⟨s,e,⟨base,up,data⟩,rfl⟩
    have S i (hi : i≤N) : 0≤s i := by
      induction i with
      | zero => exact base.ge
      | succ j ih => exact (ih (by omega)).trans (up j (by omega))
    have cap i (hi : i≤N) : s (min N (i+1))≤s (i-1)+c i := by
      obtain ⟨h,v⟩ := data i hi; linarith only [h,v]
    have last i (hi : i+1≤N) : s (i+1)≤s i+c (i+1) := by
      have h := cap (i+1) hi; simp only [Nat.add_sub_cancel] at h
      rcases eq_or_lt_of_le hi with eq|lt
      · simpa only [←eq,min_eq_left (show i+1 ≤ i+1+1 by omega)] using h
      · rw [min_eq_right (by omega)] at h; exact (up (i+1) lt).trans h
    refine ⟨S N le_rfl,?_⟩
    have best i (hi : i≤N) : s i≤F i := by
      induction i using Nat.twoStepInduction with
      | zero => rw [base,start]
      | one =>
        have z := cap 0 (by omega); rw [min_eq_right hi] at z
        simp only [Nat.zero_sub,base,zero_add] at z
        have h := last 0 hi; simp only [base,zero_add] at h; exact le_min z h
      | more i p q =>
        have z := cap (i+1) (by omega); rw [min_eq_right hi] at z
        simp only [Nat.add_sub_cancel] at z
        obtain ⟨p,q,h⟩ := And.intro (p (by omega)) (And.intro (q (by omega)) (last (i+1) hi))
        rw [step]; exact le_min (by linarith only [p,z]) (by linarith only [q,h])
    exact best N le_rfl
  · rintro ⟨ht,top⟩; let s := fun n => min t (F n)
    have clamp i : s (min N (i+1))≤s (i-1)+c i := by
      by_cases h : F (i-1)≤t
      · exact (min_le_right ..).trans ((bound i).trans_eq (by simp [s,min_eq_right h]))
      · dsimp only [s]; rw [min_eq_left (le_of_not_ge h)]
        exact (min_le_left ..).trans (le_add_of_nonneg_right (hc _))
    let e := fun i => (c i+s (i-1)-s (min N (i+1)))/2
    refine ⟨s,e,⟨by simp [s,start,ht],fun i _ => min_le_min_left _ (mono (Nat.le_succ i)),?_⟩,
      min_eq_left top⟩
    intro i _; exact ⟨by dsimp only [e]; linarith only [clamp i],by dsimp only [e]; ring⟩

end MathlibExt.Probability
