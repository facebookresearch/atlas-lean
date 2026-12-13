/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Fractional radius in aggregated quadratic folds

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups neighboring polynomial evaluations into symbols.
Summing normalized median excesses across a shifted integer grid is an additional observation
rule.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.QuarterShiftFoldExcessRuler
open Finset

/-- **Lattice sum of normalized symmetric-fold median excesses.**
For a monic quadratic with vertex at phase $c$ compare its middle sample
with the median of the samples at that key and at displacements $\pm2r$.
At distance $d$ from the vertex the excess divided by $4r$ is $(r-d)_+$
for $r>0$; use its continuous extension at zero. For $r=m+s$, $m$ a
nonnegative integer and $0\le s<1$, pair grid distances $j+c,j+1-c$.
For phases between zero and a half the displayed finite sum exhausts the
nonzero terms. A constant readout floor cancels in a phase difference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups neighboring polynomial evaluations. This lattice
survey aggregates excesses after taking the median of three symmetric quadratic samples. -/
noncomputable def sweep (m : ℕ) (s c : ℝ) := ∑ j∈range (m+1),
  (max 0 ((m:ℝ)+s-(j+c))+max 0 ((m:ℝ)+s-(j+1-c)))

private theorem diff (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    sweep m s 0-sweep m s (1/2)=min s (1-s) := by
  unfold sweep; rw [sum_range_succ,sum_range_succ]
  have eq : (∑ j∈range m,(max 0 ((m:ℝ)+s-(j+0))+max 0 ((m:ℝ)+s-(j+1-0))))=
      ∑ j∈range m,(max 0 ((m:ℝ)+s-(j+1/2))+max 0 ((m:ℝ)+s-(j+1-1/2))) := by
    apply sum_congr rfl; intro j hj
    have le : (j:ℝ)+1≤m := by exact_mod_cast (show j+1≤m by simpa using hj)
    repeat' rw [max_eq_right (by linarith only [le,hs.1])]; ring
  rw [eq,add_sub_add_left_eq_sub]
  have u : (m:ℝ)+s-(m+0)=s := by ring
  have v : (m:ℝ)+s-(m+1-0)=s-1 := by ring
  have w : (m:ℝ)+s-(m+1/2)=s-1/2 := by ring
  have z : (m:ℝ)+s-(m+1-1/2)=s-1/2 := by ring
  rw [u,v,w,z,max_eq_right hs.1,max_eq_left (sub_nonpos.mpr hs.2)]
  by_cases h : s≤1/2
  · rw [max_eq_left (sub_nonpos.mpr h),min_eq_left (by linarith only [h])]; ring
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h)),min_eq_right (by linarith only [h])]; ring


/-- **A quarter-cell change identifies the fractional radius but no integer part.**
Both fits have arbitrary nonnegative integer parts and fractional radii in
$[0,1)$. Compare only the integer-phase minus half-cell-phase sum. At one
radius equality allows precisely an identical or reflected fraction. Repeat
the comparison after increasing both radii by one quarter, carrying into the
integer part when necessary. Together the two comparisons identify the
fraction exactly and remain unchanged under any integer change to the radius.
No individually addressed lattice values are observed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan uses folded evaluation symbols. The two phase
differences here isolate subcell information otherwise lost by summing the whole field of
readings. -/
theorem ruler (m n : ℕ) (s t : ℝ) (fs : s ∈ Set.Ico (0 : ℝ) 1) (ft : t ∈ Set.Ico (0 : ℝ) 1) :
    let read := fun m s ↦ sweep m s 0-sweep m s (1/2)
    let bump := fun (m : ℕ) (s : ℝ) ↦ if s<3/4 then read m (s+1/4) else read (m+1) (s-3/4)
    (read m s=read n t ↔ s=t ∨ s+t=1) ∧ ((read m s=read n t ∧ bump m s=bump n t) ↔ s=t) := by
  intro read bump; have a := diff m s ⟨fs.1,fs.2.le⟩; have b := diff n t ⟨ft.1,ft.2.le⟩
  change read m s=min s (1-s) at a; change read n t=min t (1-t) at b
  have mirror (p q : ℝ) : min p (1-p)=min q (1-q) ↔ p=q ∨ p+q=1 := by
    rw [min_def,min_def]
    split_ifs <;> constructor <;> intro h <;>
      first | (rcases h with h|h <;> linarith) | (left; linarith) | (right; linarith)
  have first : read m s=read n t ↔ s=t ∨ s+t=1 := by rw [a,b,mirror]
  let frac := fun s : ℝ ↦ if s<3/4 then s+1/4 else s-3/4
  have shifted (k : ℕ) (u : ℝ) (ok : u∈Set.Ico (0:ℝ) 1) : bump k u=min (frac u) (1-frac u) := by
    dsimp only [bump,frac]; split_ifs with cut
    · apply diff; constructor <;> linarith only [cut,ok.1,ok.2]
    · apply diff; constructor <;> linarith only [cut,ok.1,ok.2]
  refine ⟨first,?_⟩; rw [first,shifted m s fs,shifted n t ft,mirror]
  constructor
  · rintro ⟨same,h⟩; dsimp [frac] at h
    rcases same with eq|eq
    · exact eq
    · split_ifs at h <;> rcases h with h|h <;> linarith only [eq,h,fs.1,fs.2,ft.1,ft.2]
  · rintro rfl; exact ⟨Or.inl rfl,Or.inl rfl⟩

end MathlibExt.InformationTheory.QuarterShiftFoldExcessRuler
