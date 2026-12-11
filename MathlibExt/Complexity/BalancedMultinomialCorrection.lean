/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Stirling Finset Real Filter
open scoped Topology BigOperators

/-- **The balanced multinomial correction has an exact fixed-order asymptotic.**
For $r\ge1$, let $M_k=(rk)!/((k!)^r r^{rk})$, the probability that $rk$ independent
uniform labels from $r$ categories have equal counts. This mass is at most one. As $k$
grows, $(\sqrt k)^{r-1}M_k$ tends to $\sqrt r/(\sqrt{2\pi})^{r-1}$. The corresponding
$2r$th root therefore has power-law exponent $-(r-1)/(4r)$, with its leading constant
obtained by taking the same root of this limit.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.38(d–e), p. 278, which asks for the unit upper bound and
fixed-even-order polynomial asymptotic of the factorial correction. The factorial upper bound
and exact normalized leading constant are proved here via the multinomial theorem and Stirling;
the matching count bound of part (c) is not reproved. -/
theorem balanced_multinomial_correction (r : ℕ) (hr : 0 < r) :
    let M := fun k : ℕ => ((r*k).factorial:ℝ) / ((k.factorial:ℝ)^r * (r:ℝ)^(r*k))
    let B := sqrt (r:ℝ) / (sqrt (2*π))^(r-1)
    (∀ k, 0 < M k ∧ M k ≤ 1) ∧ Tendsto (fun k : ℕ => (sqrt k)^(r-1)*M k) atTop (𝓝 B) ∧
      Tendsto (fun k : ℕ => (sqrt k)^((r-1:ℕ)/(2*(r:ℝ))) * M k^(1/(2*(r:ℝ))))
        atTop (𝓝 (B^(1/(2*(r:ℝ))))) := by
  intro M B; have rp : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have bound k : 0<M k ∧ M k≤1 := by
    let s : Finset (Fin r) := univ; let v := fun _ : Fin r => k
    have eq := sum_pow_eq_sum_piAntidiag s (fun _ => (1:ℕ)) (r*k)
    have hv : v∈piAntidiag s (r*k) := by simp [s,v,mem_piAntidiag]
    have le := single_le_sum (f := fun g => Nat.multinomial s g * ∏ i∈s, (1:ℕ)^g i)
      (fun _ _ => Nat.zero_le _) hv
    simp only [Nat.cast_id,one_pow,prod_const_one,mul_one] at eq le
    rw [← eq] at le
    have le' : Nat.multinomial s v ≤ r^(r*k) := by simpa [s] using le
    have spec : k.factorial^r * Nat.multinomial s v = (r*k).factorial := by
      simpa [s,v] using Nat.multinomial_spec s v
    have bl : (r*k).factorial ≤ k.factorial^r * r^(r*k) := by
      rw [← spec]; exact Nat.mul_le_mul_left _ le'
    dsimp only [M]; exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast bl)⟩
  have lim := tendsto_stirlingSeq_sqrt_pi
  have comp : Tendsto (fun k : ℕ => r*k) atTop atTop := tendsto_id.const_mul_atTop' hr
  have ratio := (lim.comp comp).div (lim.pow r) (by positivity : sqrt π ^ r ≠ 0)
  let L := fun k : ℕ => (sqrt k)^(r-1)*M k
  have key {k : ℕ} (hk : 0<k) : L k = (sqrt r/(sqrt 2)^(r-1)) *
      (stirlingSeq (r*k) / (stirlingSeq k)^r) := by
    dsimp only [L,M,stirlingSeq]; rw [Nat.cast_mul,show 2*((r:ℝ)*k)=(2*k)*r by ring,
      sqrt_mul (by positivity),sqrt_mul (by norm_num : (0:ℝ)≤2)]
    have t : ((r:ℝ)*k/exp 1)^(r*k) = (r:ℝ)^(r*k)*((k:ℝ)/exp 1)^(r*k) := by
      rw [mul_div_assoc,mul_pow]
    rw [t,show ((k:ℝ)/exp 1)^(r*k)=(((k:ℝ)/exp 1)^k)^r by rw [← pow_mul,Nat.mul_comm k r]]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    simp only [Nat.succ_sub_one,div_pow,mul_pow]
    rw [pow_succ (sqrt 2) j,pow_succ (sqrt (k:ℝ)) j]
    field_simp
  have limit : Tendsto L atTop (𝓝 B) := by
    have h := ratio.const_mul (sqrt r/(sqrt 2)^(r-1))
    have val : sqrt r/(sqrt 2)^(r-1)*(sqrt π/(sqrt π)^r)=B := by
      dsimp only [B]; rw [sqrt_mul (by norm_num : (0:ℝ)≤2),mul_pow]
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
      simp only [Nat.succ_sub_one,pow_succ]; field_simp
    rw [val] at h; apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk using (key hk).symm
  refine ⟨bound,limit,?_⟩
  have lim' := limit.rpow_const (p := 1/(2*(r:ℝ))) (Or.inr (by positivity))
  apply lim'.congr'; apply Eventually.of_forall; intro k
  dsimp only [L]; rw [mul_rpow (by positivity) (bound k).1.le, ← rpow_natCast_mul (sqrt_nonneg _)]
  congr 2; ring

end MathlibExt.Complexity
