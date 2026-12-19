/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Closest point on a mixture segment in variation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, mixtures, pp. 173–174. Vadhan defines
statistical difference and discusses convex combinations of flat laws. The segment minimization
and endpoint certificates are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MixtureSegmentVariationProjection
open Finset
variable {I : Type*} [Fintype I]

/-- **Loss along a finite mixture segment.** Compare the target mass $q_i$ with
$p_i+x(d_i-p_i)$ at each label. The sum of absolute differences is twice the total
variation for normalized probability tables; the formula also applies to signed arrays.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, mixtures, pp. 173–174. Vadhan gives the
finite absolute-sum expression for statistical distance. The mixture parameter here ranges over
the closed unit interval. -/
noncomputable def loss (p d q : I → ℝ) (x : ℝ) := ∑ i,|p i+x*(d i-p i)-q i|

/-- **Complete constrained optimality certificate for the mixing weight.** Every
coordinate that moves contributes its speed times the distance to its crossing parameter;
stationary coordinates contribute constant error. At a candidate weight, let $L,R,E$
be the total absolute speeds with crossings strictly left, strictly right and exactly
there. At any weight below one, optimality requires $R\le L+E$. At any weight above
zero it requires $L\le R+E$. Together those conditions are sufficient, including at
the endpoints. Zero speeds carry no weight regardless of the crossing assigned to them.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169; §6.1.2, mixtures, pp. 173–174. Vadhan defines
statistical distance and considers finite mixtures. The projection criterion and endpoint
conditions are proved here. -/
theorem optimal (p d q : I → ℝ) (x : ℝ) (unit : x ∈ Set.Icc (0 : ℝ) 1) :
    let v := fun i ↦ d i-p i; let w := fun i ↦ |v i|; let z := fun i ↦ (q i-p i)/v i
    let C := ∑ i,if v i=0 then |p i-q i| else 0
    let L := ∑ i,if z i<x then w i else 0; let R := ∑ i,if x<z i then w i else 0
    let E := ∑ i,if z i=x then w i else 0
    (∀ y,loss p d q y=C+∑ i,w i*|y-z i|) ∧
      ((∀ y,y ∈ Set.Icc (0:ℝ) 1 → loss p d q x ≤ loss p d q y) ↔
        (x<1 → R ≤ L+E) ∧ (0<x → L ≤ R+E)) := by
  classical
  intro v w z C L R E
  have rep y : loss p d q y=C+∑ i,w i*|y-z i| := by
    dsimp only [loss,C]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; by_cases h : v i=0
    · simp [w,h,v] at *
    · rw [ite_eq_right h,zero_add]; change |p i+y*v i-q i|=|v i| * |y-(q i-p i)/v i|
      rw [← abs_mul]; congr 1; field_simp; ring
  let sl := fun i ↦ if z i<x then w i else if x<z i then -w i else w i
  let sr := fun i ↦ if z i<x then -w i else if x<z i then w i else w i
  have ssum : (∑ i,sl i)=L+E-R ∧ (∑ i,sr i)=R+E-L := by
    dsimp only [L,R,E]; constructor <;> rw [← sum_add_distrib,← sum_sub_distrib] <;>
      apply sum_congr rfl <;> intro i _ <;> dsimp only [sl,sr] <;> split_ifs <;> grind
  have step (h : ℝ) : loss p d q (x+h)-loss p d q x=∑ i,w i*(|x+h-z i|-|x-z i|) := by
    rw [rep,rep,add_sub_add_left_eq_sub,← sum_sub_distrib]; simp_rw [mul_sub]
  have right h (hp : 0≤h) i : h*sl i ≤ w i*(|x+h-z i|-|x-z i|) := by
    have wi : 0 ≤ w i := abs_nonneg _
    dsimp [sl]; split_ifs <;> simp only [abs,max_def] <;> split_ifs <;> nlinarith
  have left h (hp : 0≤h) i : h*sr i ≤ w i*(|x-h-z i|-|x-z i|) := by
    have wi : 0 ≤ w i := abs_nonneg _
    dsimp [sr]; split_ifs <;> simp only [abs,max_def] <;> split_ifs <;> nlinarith
  let gap := fun i : I ↦ |z i-x|
  let gaps := (univ.image gap).filter (0<·)
  have member (i : I) (hi : z i≠x) : gap i ∈ gaps :=
    mem_filter.mpr ⟨mem_image_of_mem gap (mem_univ i),abs_pos.mpr (sub_ne_zero.mpr hi)⟩
  obtain ⟨eps,ep,near⟩ : ∃ eps:ℝ,0<eps ∧ ∀ i,z i≠x → eps≤|z i-x| := by
    by_cases ne : gaps.Nonempty
    · exact ⟨gaps.min' ne,(mem_filter.mp (min'_mem gaps ne)).2,fun i hi ↦
        min'_le gaps (gap i) (member i hi)⟩
    · exact ⟨1,by norm_num,fun i hi ↦ (ne ⟨gap i,member i hi⟩).elim⟩
  have exactR h (hp : 0≤h) (small : h≤eps) i : w i*(|x+h-z i|-|x-z i|)=h*sl i := by
    rcases lt_trichotomy (z i) x with e|e|e
    · rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; simp [sl,e]; ring
    · simp [sl,e,abs_of_nonneg hp,mul_comm]
    · have le := near i e.ne'; rw [abs_of_nonneg (by linarith)] at le
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      simp [sl,e,not_lt.mpr e.le]; ring
  have exactL h (hp : 0≤h) (small : h≤eps) i : w i*(|x-h-z i|-|x-z i|)=h*sr i := by
    rcases lt_trichotomy (z i) x with e|e|e
    · have le := near i e.ne; rw [abs_of_nonpos (by linarith)] at le
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; simp [sr,e]; ring
    · simp [sr,e,abs_of_nonneg hp,mul_comm]
    · rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      simp [sr,not_lt.mpr e.le]; ring
  refine ⟨rep,⟨?_,?_⟩⟩
  · intro best; constructor
    · intro interior; let h := min (1-x) eps; have hp : 0<h := lt_min (by linarith) ep
      have u := best (x+h) ⟨by linarith [unit.1],by linarith [min_le_left (1-x) eps]⟩
      have id := step h; simp_rw [exactR h hp.le (min_le_right ..),← mul_sum,ssum.1] at id
      have sign : 0 ≤ h*(L+E-R) := by linarith
      linarith [nonneg_of_mul_nonneg_right sign hp]
    · intro interior; let h := min x eps; have hp : 0<h := lt_min interior ep
      have u := best (x-h) ⟨by linarith [min_le_left x eps],by linarith [unit.2]⟩
      have id := step (-h); simp only [← sub_eq_add_neg] at id
      simp_rw [exactL h hp.le (min_le_right ..),← mul_sum,ssum.2] at id
      linarith [nonneg_of_mul_nonneg_right (show 0 ≤ h*(R+E-L) by linarith) hp]
  · rintro ⟨hr,hl⟩ y uy; rcases lt_trichotomy x y with e|e|e
    · have bd := sum_le_sum (s := univ) (fun i _ ↦ right (y-x) (by linarith) i)
      rw [← mul_sum,ssum.1,← step] at bd; simp only [add_sub_cancel] at bd
      nlinarith [mul_nonneg (sub_nonneg.mpr e.le)
        (show 0≤L+E-R by linarith [hr (by linarith [uy.2])])]
    · rw [e]
    · have bd := sum_le_sum (s := univ) (fun i _ ↦ left (x-y) (by linarith) i)
      rw [← mul_sum,ssum.2] at bd; have id := step (-(x-y)); simp only [← sub_eq_add_neg] at id
      have z : x-(x-y)=y := by ring
      rw [z] at id bd; nlinarith [mul_nonneg (sub_nonneg.mpr e.le)
        (show 0≤R+E-L by linarith [hl (by linarith [uy.1])])]

end MathlibExt.Probability.MixtureSegmentVariationProjection
