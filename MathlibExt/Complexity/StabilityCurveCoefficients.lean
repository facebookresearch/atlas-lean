/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Filter Real
open scoped Topology BigOperators

private lemma remainder (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (sm : Summable a) (tot : ∑' k, a k ≤ 1)
    {r : ℝ} (rp : 0 < r) (r1 : r ≤ 1) (k : ℕ) :
    |((∑' j, r^j*a j)-(∑ j∈range k,r^j*a j))/r^k-a k| ≤ r := by
  let g j := r^j*a j
  have sg : Summable g := sm.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg rp.le _) (ha j))
    (fun j => mul_le_of_le_one_left (ha j) (pow_le_one₀ rp.le r1))
  have sum := sg.sum_add_tsum_nat_add (k+1); rw [sum_range_succ] at sum
  let tail := ∑' j,g (j+(k+1))
  have non : 0≤tail := tsum_nonneg (fun _ => mul_nonneg (pow_nonneg rp.le _) (ha _))
  have T : (∑' j,a (j+(k+1)))≤1 := by
    have t := sm.sum_add_tsum_nat_add (k+1)
    linarith only [t,tot,sum_nonneg (s := range (k+1)) fun j _ => ha j]
  have ub : tail ≤ r^(k+1) := by
    have b := (sg.comp_injective (add_left_injective (k+1))).tsum_le_tsum
      (g := fun j => r^(k+1)*a (j+(k+1))) (fun j => mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one rp.le r1 (by omega : k+1≤j+(k+1))) (ha _))
      (((summable_nat_add_iff (k+1)).mpr sm).mul_left _)
    apply b.trans; rw [tsum_mul_left]; exact mul_le_of_le_one_right (pow_nonneg rp.le _) T
  change |((∑' j,g j)-∑ j∈range k,g j)/r^k-a k|≤r
  have pos := pow_pos rp k; rw [← sum,show g k=r^k*a k from rfl]
  rw [show ((∑ j∈range k,g j)+r^k*a k+(∑' j,g (j+(k+1)))-∑ j∈range k,g j)/r^k-a k=tail/r^k by
    dsimp [tail]; field_simp; ring,abs_of_nonneg (div_nonneg non pos.le)]
  exact (div_le_iff₀ pos).mpr (by simpa only [pow_succ,mul_comm r] using ub)

/-- **Pointwise stability limits determine each fixed Fourier level.**
For real cube scores in possibly different dimensions, assume all uniform second moments
are at most one. Suppose their noise stabilities converge at every correlation strictly
between zero and one to a power series with nonnegative summable coefficients of total at
most one. Then at every fixed degree the squared Fourier weight tends to that degree's
coefficient of the limiting series. The limit of the stability curves is a hypothesis;
no particular majority stability asymptotic is required.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.25, p. 137, which asks to recover the limiting majority level
weights from convergence of the stability curves to the arcsine series. The coefficient-transfer
principle is proved here for varying cube dimensions and an arbitrary summable nonnegative
limiting spectrum, conditional on the limiting curve; no majority convergence theorem is assumed
as a fact. -/
theorem stability_curve_coefficients (n : ℕ → ℕ) (f : (m : ℕ) → BoolCube (n m) → ℝ)
    (energy : ∀ m, (𝔼 x, f m x ^ 2) ≤ 1) (b : ℕ → ℝ) (bn : ∀ k, 0 ≤ b k) (sb : Summable b)
    (mass : (∑' j, b j) ≤ 1) (curves : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun m => boolNoiseStab r (f m)) atTop (𝓝 (∑' j, r ^ j * b j))) :
    ∀ k, Tendsto (fun m => ∑ S with S.card = k, boolFourierCoeff (n m) (f m) S ^ 2)
      atTop (𝓝 (b k)) := by
  let W m k := ∑ S : Finset (Fin (n m)) with S.card=k,boolFourierCoeff (n m) (f m) S^2
  have wn m k : 0≤W m k := sum_nonneg fun _ _ => sq_nonneg _
  have supp m k (hk : k∉range (n m+1)) : W m k=0 := by
    dsimp [W]; apply sum_eq_zero; intro S hs; have := (mem_filter.mp hs).2
    have le := (card_le_univ S).trans_eq (Fintype.card_fin _); simp only [mem_range] at hk; omega
  have sm m : Summable (W m) := summable_of_ne_finset_zero (supp m)
  have all m r : (∑' k,r^k*W m k)=boolNoiseStab r (f m) := by
    rw [tsum_eq_sum (s := range (n m+1)) (fun j hj => by rw [supp m j hj,mul_zero]),
      boolNoiseStab_eq_sum]
    dsimp only [W]; simp_rw [mul_sum]
    convert sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin (n m)))))
      (t := range (n m+1))
      (g := Finset.card) (fun S _ => mem_range.mpr
        (Nat.lt_succ_of_le ((card_le_univ S).trans_eq (Fintype.card_fin _))))
      (fun S => r^S.card*boolFourierCoeff (n m) (f m) S^2) using 1
    apply sum_congr rfl; intro k _; apply sum_congr rfl; intro S hs; rw [(mem_filter.mp hs).2]
  have bound m : ∑' j,W m j ≤1 := by simpa using (all m (1:ℝ)).le.trans (by simpa using energy m)
  intro k; change Tendsto (fun m => W m k) atTop (𝓝 (b k))
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    apply Metric.tendsto_nhds.mpr; intro ε hp
    let r := min (ε/8) (1/2:ℝ); have rp : 0<r := lt_min (by linarith) (by norm_num)
    have r1 : r<1 := lt_of_le_of_lt (min_le_right ..) (by norm_num)
    have re : r≤ε/8 := min_le_left ..
    let est (a : ℕ → ℝ) := ((∑' j,r^j*a j)-(∑ j∈range k,r^j*a j))/r^k
    have seq : Tendsto (fun m => est (W m)) atTop (𝓝 (est b)) := by
      dsimp only [est]; simp_rw [all]; apply Tendsto.div_const; apply (curves r ⟨rp,r1⟩).sub
      exact tendsto_finsetSum _ fun j hj => (ih j (mem_range.mp hj)).const_mul _
    filter_upwards [(Metric.tendsto_nhds.mp seq) (ε/2) (by linarith)] with m hm
    have u := remainder (W m) (wn m) (sm m) (bound m) rp r1.le k
    have v := remainder b bn sb mass rp r1.le k
    change |est (W m)-W m k|≤r at u; change |est b-b k|≤r at v
    rw [Real.dist_eq] at hm ⊢; rw [abs_lt]; rw [abs_le] at u v; rw [abs_lt] at hm
    constructor <;> linarith [u.1,u.2,v.1,v.2,hm.1,hm.2]

end BooleanCube
