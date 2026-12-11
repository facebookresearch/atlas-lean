/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real Set Filter
open scoped Topology

/-- **Near-optimal noncoherent fading requires energy at unbounded amplitudes.**
For noise power $N>0$, the divergence in nats from an energy-$s$ Rayleigh fading output to
the zero-input output is $D(s)=s/N-\log(1+s/N)$. The supremum of $D(s)/s$ over $s>0$ is
$1/N$, and it is not attained at finite energy. For any finite list of nonnegative input
energies with positive total, the fraction of energy carried by entries at most $A>0$ is
at most $(1/N-\sum D(s_i)/\sum s_i)A/\log(1+A/N)$. Consequently that fraction must vanish
at every fixed cutoff as divergence per energy approaches its supremum.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §21.3, (21.11), pp. 416–417, gives the Rayleigh divergence per unit cost,
its supremum, and the qualitative flash-signaling requirement. Starting from the divergence in
nats, this formalization proves an explicit finite-list bound on the fraction of energy below or
at each cutoff.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fading_flash_energy {N : ℝ} (hN : 0 < N) :
    let D := fun s : ℝ => s/N-log (1+s/N)
    let r := fun s => D s/s
    (∀ s, 0<s → r s < 1/N) ∧ Tendsto r atTop (𝓝 (1/N)) ∧ sSup (r '' Ioi 0) = 1/N ∧
      ∀ {I : Type*} [Fintype I] (s : I → ℝ), (∀ i, 0 ≤ s i) → 0 < ∑ i, s i →
        ∀ A : ℝ, 0 < A → (∑ i, if s i ≤ A then s i else 0)/(∑ i, s i) ≤
          (1/N-(∑ i, D (s i))/(∑ i, s i))*A/log (1+A/N) := by
  intro D r
  have value s (hs : 0<s) : r s=1/N-log (1+s/N)/s := by dsimp [r,D]; field_simp
  have lp s (hs : 0<s) : 0<log (1+s/N) := log_pos (by linarith [div_pos hs hN])
  have ub s (hs : 0<s) : r s<1/N := by rw [value s hs]; linarith [div_pos (lp s hs) hs]
  have tend : Tendsto (fun s : ℝ => 1+s/N) atTop atTop :=
    tendsto_atTop_mono (fun s : ℝ => show s/N ≤ 1+s/N by linarith) (tendsto_id.atTop_div_const hN)
  have rem := (tendsto_pow_log_div_mul_add_atTop N (-N) 1 hN.ne').comp tend
  have lim : Tendsto r atTop (𝓝 (1/N)) := by
    have lr : Tendsto (fun s => log (1+s/N)/s) atTop (𝓝 0) := by
      apply rem.congr'; filter_upwards with s; dsimp; rw [pow_one]; congr 1; field_simp; ring
    apply (show Tendsto (fun s => 1/N-log (1+s/N)/s) atTop (𝓝 (1/N)) by
      simpa using lr.const_sub (1/N)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs; exact (value s hs).symm
  have bdd : BddAbove (r '' Ioi 0) := ⟨_,by rintro _ ⟨s,hs,rfl⟩; exact (ub s hs).le⟩
  refine ⟨ub,lim,le_antisymm
    (csSup_le ⟨_,⟨1,one_pos,rfl⟩⟩ (by rintro _ ⟨s,hs,rfl⟩; exact (ub s hs).le))
    (le_of_tendsto lim ((eventually_gt_atTop 0).mono fun s hs => le_csSup bdd ⟨s,hs,rfl⟩)),?_⟩
  intro I _ s hs sum0 A hA
  have row i : (if s i ≤ A then s i else 0)*(log (1+A/N)/A) ≤ log (1+s i/N) := by
    by_cases h : s i ≤ A
    · let w := s i/A; have w0 : 0≤w := div_nonneg (hs _) hA.le
      have w1 : w≤1 := (div_le_one hA).mpr h
      have j := strictConcaveOn_log_Ioi.concaveOn.2 (x := (1:ℝ)) (y := 1+A/N) one_pos
        (show 0<1+A/N from add_pos one_pos (div_pos hA hN))
        (sub_nonneg.mpr w1) w0 (sub_add_cancel 1 w)
      simp only [smul_eq_mul,log_one,mul_zero,zero_add,mul_one] at j
      have e : 1-w+w*(1+A/N)=1+s i/N := by dsimp [w]; field_simp [hA.ne',hN.ne']; ring
      rw [e] at j; rw [ite_eq_left h]; convert j using 1; dsimp only [w]; ring
    · simp [h,log_nonneg (by linarith [div_nonneg (hs i) hN.le] : 1≤1+s i/N)]
  have le := sum_le_sum (s := univ) fun i _ => row i
  rw [← sum_mul] at le
  have tot : ∑ i, D (s i) = (∑ i, s i)/N - ∑ i, log (1+s i/N) := by
    dsimp [D]; rw [sum_sub_distrib,← sum_div]
  rw [tot]; apply (le_div_iff₀ (lp A hA)).mpr
  have e := mul_le_mul_of_nonneg_right le (show 0 ≤ A/(∑ i, s i) from div_nonneg hA.le sum0.le)
  convert e using 1 <;> field_simp [sum0.ne',hA.ne',hN.ne']; ring

end InformationTheory
