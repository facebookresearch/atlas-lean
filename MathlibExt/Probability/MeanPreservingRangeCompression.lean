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
# Mean-preserving fixed-width compression of scores

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance of sample scores,
pp. 68–69. Vadhan estimates averages of scores in a bounded range. The optimal compression of an
arbitrary finite score to a fixed width is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MeanPreservingRangeCompression
open Finset
variable {I : Type*} [Fintype I]

/-- **Clip to a translated interval.** At proposed lower endpoint $t$ and nonnegative
width $w$, keep values inside the interval and replace values outside by the nearer end.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance of sample scores,
pp. 68–69. Vadhan studies averages of bounded scores. This clipping rule transforms the input
scores. -/
def clip (w t z : ℝ) := min (t+w) (max t z)

/-- **Mean-preserving least-square range compression.** Given real scores on a
nonempty finite set with nonnegative sampling weights of positive total, prescribe a
nonnegative maximum range width. Some translated clipping interval preserves the weighted
mean. Its clipped score minimizes squared distortion among all tables fitting any interval
of that width, even if a competitor does not preserve the mean. Excess distortion is at
least the weighted squared difference from the clipped table. Equality of distortion
holds exactly when the two tables agree on every positive-weight atom. Different choices
of lower endpoint are not asserted to be unique.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance of sample scores,
pp. 68–69. Vadhan asks for the average of a bounded oracle. The translated clipping optimum and
its excess-distortion certificate are proved here. -/
theorem optimum [Nonempty I] (p f : I → ℝ) (nn : ∀ i, 0 ≤ p i) (width : ℝ) (hw : 0 ≤ width)
    :
    let err := fun (g : I → ℝ) ↦ ∑ i,p i*(f i-g i)^2
    ∃ t : ℝ,let h := fun i ↦ clip width t (f i)
      (∑ i,p i*h i)=(∑ i,p i*f i) ∧ (∀ i,h i ∈ Set.Icc t (t+width)) ∧
      ∀ s (g : I → ℝ),(∀ i,g i ∈ Set.Icc s (s+width)) →
        err h+(∑ i,p i*(g i-h i)^2)≤err g ∧ (err h=err g ↔ ∀ i,0<p i → h i=g i) := by
  classical
  intro err
  let d := fun t : ℝ ↦ ∑ i,p i*(clip width t (f i)-f i)
  have cont : Continuous d := by dsimp [d,clip]; fun_prop
  obtain ⟨lo,_,lower⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨hi,_,upper⟩ := exists_max_image univ f univ_nonempty
  have dl : d (f lo-width)≤0 := sum_nonpos (fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (nn _) (by
    dsimp [clip]; linarith [min_le_left (f lo-width+width) (max (f lo-width) (f i)),
      lower i (mem_univ _)]))
  have dh : 0≤d (f hi) := sum_nonneg (fun i _ ↦ mul_nonneg (nn _) (sub_nonneg.mpr (le_min
    (by linarith [upper i (mem_univ _)]) (le_max_right ..))))
  obtain ⟨t,root⟩ := intermediate_value_univ _ _ cont ⟨dl,dh⟩
  let h := fun i ↦ clip width t (f i)
  have equal : (∑ i,p i*h i)=∑ i,p i*f i := by
    change (∑ i,p i*(h i-f i))=0 at root; simp_rw [mul_sub,sum_sub_distrib] at root; linarith
  have inside i : h i ∈ Set.Icc t (t+width) :=
    ⟨le_min (by linarith) (le_max_left ..),min_le_left ..⟩
  refine ⟨t,equal,inside,?_⟩; intro s g limits
  have dot i : 0≤(h i-f i)*(g i-h i-(s-t)) := by
    rcases lt_trichotomy (f i) t with low|atT|above
    · have eq : h i=t := by simp [h,clip,max_eq_left low.le,min_eq_right (by linarith : t≤t+width)]
      rw [eq]; exact mul_nonneg (by linarith) (by linarith [(limits i).1])
    · simp [h,clip,atT,min_eq_right (by linarith : t≤t+width)]
    · by_cases high : t+width≤f i
      · have eq : h i=t+width := by simp [h,clip,max_eq_right above.le,min_eq_left high]
        rw [eq]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(limits i).2])
      · have eq : h i=f i := by simp [h,clip,max_eq_right above.le,min_eq_right (le_of_not_ge high)]
        simp [eq]
  have z : (∑ i,p i*(h i-f i))=0 := by simp_rw [mul_sub,sum_sub_distrib,equal,sub_self]
  have linear : 0 ≤ ∑ i,p i*(h i-f i)*(g i-h i) := by
    have v := sum_nonneg (s := univ) (fun i _ ↦ mul_nonneg (nn i) (dot i))
    have part i : p i*((h i-f i)*(g i-h i-(s-t)))=
        p i*(h i-f i)*(g i-h i)-(p i*(h i-f i))*(s-t) := by ring
    simpa only [part,sum_sub_distrib,← sum_mul,z,zero_mul,sub_zero] using v
  have cell i : p i*(f i-g i)^2=
      p i*(f i-h i)^2+p i*(g i-h i)^2+2*(p i*(h i-f i)*(g i-h i)) := by ring
  have id : err g=err h+(∑ i,p i*(g i-h i)^2)+2*(∑ i,p i*(h i-f i)*(g i-h i)) := by
    dsimp only [err]; simp_rw [cell,sum_add_distrib,← mul_sum]
  have bound : err h+(∑ i,p i*(g i-h i)^2)≤err g := by linarith
  refine ⟨bound,⟨?_,?_⟩⟩
  · intro eq i w; have pos i : 0≤p i*(g i-h i)^2 := mul_nonneg (nn i) (sq_nonneg _)
    have zero : (∑ i,p i*(g i-h i)^2)=0 := by linarith [sum_nonneg (s := univ) (fun i _ ↦ pos i)]
    have each := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ pos i)).mp zero i (mem_univ i)
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp each).resolve_left w.ne'))).symm
  · intro same; apply sum_congr rfl; intro i _; by_cases no : p i=0; · simp [no]
    rw [same i (lt_of_le_of_ne (nn i) (Ne.symm no))]

end MathlibExt.Probability.MeanPreservingRangeCompression
