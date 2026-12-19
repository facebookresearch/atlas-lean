/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Finset
open scoped BigOperators

/-- **A pooled repeat-disagreement rate below its peak admits exactly two prevalences.**
Let $a_i,b_i>0$ be the known label probabilities conditional on a positive or negative
binary response. At prevalence $t$, the mixture gives the label masses; conditional
on a label the two responses are independent with that label's posterior bias. The
chance of disagreeing rises strictly to a unique interior peak and falls strictly
afterwards. Every positive probability below the peak has one fit on each side.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.24, p. 214, relates a squared deviation under resampling
to a coordinate variance. The two-prevalence ambiguity from one unlabelled repeat-disagreement
rate and known conditional label histograms is proved here. -/
theorem replicate_disagreement_prevalence {I : Type*} [Fintype I] [Nonempty I]
    (a b : I → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    let m := fun t i => t*a i+(1-t)*b i; let post := fun t i => t*a i/m t i
    let D := fun t : ℝ => ∑ i,m t i*2*post t i*(1-post t i)
    ∃ z∈Ioo (0:ℝ) 1,StrictMonoOn D (Icc 0 z) ∧ StrictAntiOn D (Icc z 1) ∧
      ∀ e∈Ioo (0:ℝ) (D z),(∃! l,l∈Ioo (0:ℝ) z ∧ D l=e) ∧ (∃! h,h∈Ioo z 1 ∧ D h=e) := by
  classical
  intro m post D
  have pos t (h : t∈Icc (0:ℝ) 1) i : 0<m t i := by
    by_cases zero : t=0; · subst t; simpa [m] using pb i
    dsimp only [m]
    exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne h.1 (Ne.symm zero)) (pa i))
      (mul_nonneg (sub_nonneg.mpr h.2) (pb i).le)
  let f := fun t i => 2*a i*b i*t*(1-t)/m t i
  have form t (ht : t∈Icc (0:ℝ) 1) : D t=∑ i,f t i := by
    dsimp only [D]; apply sum_congr rfl; intro i _; dsimp only [post,f]
    field_simp [(pos _ ht i).ne']; dsimp only [m]; ring
  have cont : ContinuousOn D (Icc 0 1) := by
    apply ContinuousOn.congr (f := fun t => ∑ i,f t i) _ form
    dsimp only [f,m]; fun_prop (disch := intro t ht; exact (pos t ht _).ne')
  have strict x y t (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (lt : x<y) (ht : t∈Ioo (0:ℝ) 1) :
      (1-t)*D x+t*D y<D ((1-t)*x+t*y) := by
    let z := (1-t)*x+t*y
    have hz : z∈Icc (0:ℝ) 1 :=
      ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) hx.1) (mul_nonneg ht.1.le hy.1),by
        dsimp only [z]
        nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr hx.2),
          mul_nonneg ht.1.le (sub_nonneg.mpr hy.2)]⟩
    change _<D z; rw [form x hx,form y hy,form z hz,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_lt_sum_of_nonempty univ_nonempty; intro i _
    have gap : f z i-((1-t)*f x i+t*f y i)=
        2*(a i)^2*(b i)^2*t*(1-t)*(y-x)^2/(m x i*m y i*m z i) := by
      dsimp only [f]; field_simp [(pos x hx i).ne',(pos y hy i).ne',(pos z hz i).ne']
      dsimp only [m,z]; ring
    apply sub_pos.mp; rw [gap]; have := pa i; have := pb i; have := sub_pos.mpr ht.2; have := ht.1
    exact div_pos (by have := sub_pos.mpr lt; positivity)
      (mul_pos (mul_pos (pos x hx i) (pos y hy i)) (pos z hz i))
  have d0 : D 0=0 := by rw [form 0 (by norm_num)]; simp [f]
  have d1 : D 1=0 := by rw [form 1 (by norm_num)]; simp [f]
  have peak := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) cont
  obtain ⟨z,hz,top⟩ := peak
  have peakPos : 0<D z := by
    have half := strict 0 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [d0,d1] at half; norm_num at half
    exact half.trans_le (top (by norm_num : (1/2:ℝ)∈Set.Icc 0 1))
  have z0 : 0<z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith only [peakPos,d0])
  have z1 : z<1 := lt_of_le_of_ne hz.2 (by rintro rfl; linarith only [peakPos,d1])
  have between x h y (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (l : x<h) (r : h<y) :
      min (D x) (D y)<D h := by
    let t := (h-x)/(y-x); have p := sub_pos.mpr (l.trans r)
    have ht : t∈Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr l) p,(div_lt_one p).mpr (by linarith only [r])⟩
    have eq : (1-t)*x+t*y=h := by dsimp only [t]; field_simp [p.ne']; ring
    have v := strict x y t hx hy (l.trans r) ht; rw [eq] at v
    apply lt_of_le_of_lt _ v
    have a := mul_nonneg (sub_nonneg.mpr ht.2.le) (sub_nonneg.mpr (min_le_left (D x) (D y)))
    have b := mul_nonneg ht.1.le (sub_nonneg.mpr (min_le_right (D x) (D y)))
    linarith only [a,b]
  have up : StrictMonoOn D (Icc 0 z) := by
    intro x hx y hy lt; have hx' : x∈Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hz.2⟩
    rcases lt_or_eq_of_le hy.2 with r|r
    · simpa only [min_eq_left (top hx')] using between x y z hx' hz lt r
    · subst y; by_contra! rev; have eq := le_antisymm rev (top hx')
      have mid := between x ((x+z)/2) z hx' hz (by linarith only [lt]) (by linarith only [lt])
      rw [←eq,min_self] at mid
      exact (not_lt_of_ge (top (show (x+z)/2∈Icc (0:ℝ) 1 by
        constructor <;> linarith [hx'.1,hx'.2,hz.1,hz.2]))) mid
  have down : StrictAntiOn D (Icc z 1) := by
    intro x hx y hy lt; have hy' : y∈Icc (0:ℝ) 1 := ⟨hz.1.trans hy.1,hy.2⟩
    rcases lt_or_eq_of_le hx.1 with r|r
    · simpa only [min_eq_right (top hy')] using between z x y hz hy' r lt
    · subst x; by_contra! rev; have eq := le_antisymm rev (top hy')
      have mid := between z ((y+z)/2) y hz hy' (by linarith only [lt]) (by linarith only [lt])
      rw [←eq,min_self] at mid
      exact (not_lt_of_ge (top (show (y+z)/2∈Icc (0:ℝ) 1 by
        constructor <;> linarith [hy'.1,hy'.2,hz.1,hz.2]))) mid
  refine ⟨z,⟨z0,z1⟩,up,down,fun e he => ⟨?_,?_⟩⟩
  · obtain ⟨l,hl,v⟩ := intermediate_value_Icc z0.le (cont.mono (Icc_subset_Icc le_rfl hz.2))
      (show e∈Icc (D 0) (D z) by rw [d0]; exact ⟨he.1.le,he.2.le⟩)
    have kl : 0<l := lt_of_le_of_ne hl.1 (by rintro rfl; linarith only [v,d0,he.1])
    have kz : l<z := lt_of_le_of_ne hl.2 (by rintro rfl; exact he.2.ne v.symm)
    exact ⟨l,⟨⟨kl,kz⟩,v⟩,fun j h => up.injOn ⟨h.1.1.le,h.1.2.le⟩ hl (h.2.trans v.symm)⟩
  · obtain ⟨l,hl,v⟩ := intermediate_value_Icc' z1.le (cont.mono (Icc_subset_Icc hz.1 le_rfl))
      (show e∈Icc (D 1) (D z) by rw [d1]; exact ⟨he.1.le,he.2.le⟩)
    have kz : z<l := lt_of_le_of_ne hl.1 (by rintro rfl; exact he.2.ne v.symm)
    have kl : l<1 := lt_of_le_of_ne hl.2 (by rintro rfl; linarith only [v,d1,he.1])
    exact ⟨l,⟨⟨kz,kl⟩,v⟩,fun j h => down.injOn ⟨h.1.1.le,h.1.2.le⟩ hl (h.2.trans v.symm)⟩

end MathlibExt.Probability
