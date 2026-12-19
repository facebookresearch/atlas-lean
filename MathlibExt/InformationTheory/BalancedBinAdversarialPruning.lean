/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Sharp flat-source loss after adversarial ticket removal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, statistical difference and flat sources, pp. 169, 173–174. Vadhan defines
statistical distance and uses uniform finite supports. The adversarial pruning optimum for a
balanced labeling is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BalancedBinAdversarialPruning
open Finset

/-- **Scaled deficit of an output event after deleting source tickets.** There are
$n$ output labels and equally many tickets per label. For an event containing $h$ labels,
let $z$ of the $r$ removed tickets belong to the event. The original event probability
minus its probability among survivors equals this score divided by $n$ times the surviving
ticket count. The largest positive deficit over all events is the variation distance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, statistical difference and flat sources, pp. 169, 173–174. Vadhan defines
statistical distance by output events. The integer-scaled deficit for a pruned flat source is
defined here. -/
def score (n r h z : ℕ) : ℤ := (n:ℤ)*z-(h:ℤ)*r

/-- **Only two event sizes can be needed for the worst adversarial pruning.** In an
$n$-bin labeling with positive common capacity $c$, remove exactly $r<nc$ tickets.
For an event of $h$ bins its preimage contains exactly $hc$ tickets. The largest deficit
uses the smaller of $r,hc$ deletions there. Over all events the peak is the larger of
the values at $\lfloor r/c\rfloor$ and its successor. Number the tickets in whole-bin
blocks; removing an initial interval attains both candidate values with initial bins,
so this bound applies to a fixed balanced labeling and is not a relaxation over events.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, statistical difference and flat sources, pp. 169, 173–174. Vadhan uses flat
supports and event differences. The sharp worst-event and pruning certificate for equal bins is
proved here. -/
theorem worst (n c r : ℕ) (pc : 0 < c) (live : r < n * c) :
    let k := r/c; let best := fun h ↦ score n r h (min r (h*c))
    IsGreatest {v : ℤ | ∃ h≤n,∃ T E : Finset ℕ,T ⊆ range (n*c) ∧ E ⊆ range (n*c) ∧
      T.card=h*c ∧ E.card=r ∧ v=score n r h (T∩E).card} (max (best k) (best (k+1))) := by
  intro k best
  have a : k*c≤r := Nat.div_mul_le_self r c
  have b : r<(k+1)*c := by have z := Nat.div_add_mod r c; have v := Nat.mod_lt r pc
                           dsimp only [k]; nlinarith [Nat.mul_comm c (r/c)]
  have kn : k<n := by by_contra! h; have z := Nat.mul_le_mul_right c h; omega
  have peak h : best h ≤ max (best k) (best (k+1)) := by
    by_cases e : h≤k
    · apply le_trans _ (le_max_left ..); have hc := (Nat.mul_le_mul_right c e).trans a
      dsimp only [best,score]; rw [min_eq_right hc,min_eq_right a]; push_cast
      have hh : (h:ℤ) ≤ k := by exact_mod_cast e
      have nc : (r:ℤ) ≤ (n:ℤ)*c := by exact_mod_cast live.le
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr nc)]
    · apply le_trans _ (le_max_right ..)
      have hc := b.le.trans (Nat.mul_le_mul_right c (by omega : k+1≤h))
      dsimp only [best,score]; rw [min_eq_left hc,min_eq_left b.le]; push_cast
      have hh : (k:ℤ)+1≤h := by exact_mod_cast (show k+1≤h by omega)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (Int.natCast_nonneg r)]
  have attained h (le : h≤n) : ∃ T E : Finset ℕ,T⊆range (n*c) ∧ E⊆range (n*c) ∧
      T.card=h*c ∧ E.card=r ∧ best h=score n r h (T∩E).card := by
    refine ⟨range (h*c),range r,range_mono (Nat.mul_le_mul_right c le),range_mono live.le,
      card_range _,card_range _,?_⟩
    by_cases hr : h*c≤r
    · rw [inter_eq_left.mpr (range_mono hr),card_range]; dsimp [best]; rw [min_eq_right hr]
    · rw [inter_eq_right.mpr (range_mono (by omega : r≤h*c)),card_range]
      dsimp [best]; rw [min_eq_left (by omega)]
  constructor
  · rcases le_total (best k) (best (k+1)) with h|h
    · rw [max_eq_right h]; exact ⟨_,by omega,attained (k+1) (by omega)⟩
    · rw [max_eq_left h]; exact ⟨_,kn.le,attained k kn.le⟩
  · rintro v ⟨h,_,T,E,_,_,ht,he,rfl⟩; apply le_trans _ (peak h)
    have le : (T∩E).card ≤ min r (h*c) := by
      rw [← ht,← he]
      exact le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)
    dsimp [best,score]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by positivity)) _

end MathlibExt.InformationTheory.BalancedBinAdversarialPruning
