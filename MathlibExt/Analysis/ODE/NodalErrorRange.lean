/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.FiniteElement1D
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Exact interpolation errors under a Dirichlet energy budget -/

@[expose] public section

open MathlibExt.Analysis.Integration MeasureTheory Real Set

namespace MathlibExt.Analysis.ODE.FiniteElement1D

variable (P : Partition (0 : ℝ) 1) (d : Fin (P.n + 1) → ℝ)

/-- **Attainable squared errors for linear interpolation with a fixed energy budget.**
On a partition of $[0,1]$ with cell lengths $w_i$, prescribe real nodal values $d_i$ and an
upper bound $B$ on Dirichlet energy. On cell $i$ use the unit coordinate $t$ and profiles
$u_i$ that are restrictions of real $C^1$ functions with $u_i(0)=d_i$, $u_i(1)=d_{i+1}$.
Put $\ell_i(t)=d_i+(d_{i+1}-d_i)t$. The error set consists of all
$\sum_i w_i\int_0^1(u_i-\ell_i)^2$ with $\sum_i w_i^{-1}\int_0^1(u_i')^2\le B$.
The profiles agree at the shared nodes; their derivatives need not agree there.

Source: defined here. -/
def nodalErrorRange (B : ℝ) : Set ℝ :=
  {s | ∃ u : Fin P.n → ℝ → ℝ,
    (∀ i, ContDiff ℝ 1 (u i) ∧ u i 0 = d i.castSucc ∧ u i 1 = d i.succ) ∧
    (∑ i, (∫ t in (0 : ℝ)..1, deriv (u i) t ^ 2) / width P i) ≤ B ∧
    s = ∑ i, width P i * ∫ t in (0 : ℝ)..1,
      (u i t - (d i.castSucc + (d i.succ - d i.castSucc) * t)) ^ 2}

private lemma energy_split {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (h : g 1 = g 0) (m : ℝ) :
    (∫ t in (0 : ℝ)..1, (m + deriv g t) ^ 2) = m ^ 2 + ∫ t in (0 : ℝ)..1, deriv g t ^ 2 := by
  have hc := hg.continuous_deriv le_rfl
  have hint := intervalIntegral.integral_deriv_eq_sub (a := (0 : ℝ)) (b := 1)
    (fun t _ => hg.differentiable one_ne_zero t) (hc.intervalIntegrable _ _)
  rw [h, sub_self] at hint
  simp_rw [show ∀ v : ℝ, (m + v) ^ 2 = (m ^ 2 + (2 * m) * v) + v ^ 2 by intro v; ring]
  have hi : IntervalIntegrable (fun t => (2 * m) * deriv g t) volume 0 1 :=
    (continuous_const.mul hc).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun t => deriv g t ^ 2) volume 0 1 :=
    (hc.pow 2).intervalIntegrable _ _
  have hm : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 1 := intervalIntegrable_const
  rw [intervalIntegral.integral_add (hm.add hi) hs, intervalIntegral.integral_add hm hi,
    intervalIntegral.integral_const_mul, hint]; simp

private lemma defect_bound {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {a b : ℝ}
    (ha : u 0 = a) (hb : u 1 = b) :
    (∫ t in (0 : ℝ)..1, (u t - (a + (b - a) * t)) ^ 2) ≤
      (1 / π) ^ 2 * ((∫ t in (0 : ℝ)..1, deriv u t ^ 2) - (b - a) ^ 2) := by
  let g := fun t => u t - (a + (b - a) * t)
  have hg : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have hz : g 0 = 0 := by simp [g, ha]
  have ho : g 1 = 0 := by simp [g, hb]
  have hd (t : ℝ) : (b - a) + deriv g t = deriv u t := by
    have hlin : HasDerivAt (fun x : ℝ => a + (b - a) * x) (b - a) t := by
      simpa using (((hasDerivAt_id t).const_mul (b - a)).const_add a)
    rw [show deriv g t = _ from (((hu.differentiable one_ne_zero t).hasDerivAt).sub hlin).deriv]
    ring
  have e := energy_split hg (ho.trans hz.symm) (b - a)
  simp only [hd] at e
  rw [show (∫ t in (0 : ℝ)..1, deriv u t ^ 2) - (b - a) ^ 2 = _ from sub_eq_iff_eq_add.mpr
    (e.trans (add_comm ..))]
  simpa using integral_sq_le_of_eq_zero zero_lt_one hg hz ho

private lemma sine_profile (a m A : ℝ) :
    (∫ t in (0 : ℝ)..1, deriv (fun x => a + m * x + A * sin (π * x)) t ^ 2) =
        m ^ 2 + A ^ 2 * π ^ 2 / 2 ∧
    (∫ t in (0 : ℝ)..1, (a + m * t + A * sin (π * t) - (a + m * t)) ^ 2) = A ^ 2 / 2 := by
  let g := fun t : ℝ => A * sin (π * t)
  have hg : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have hd (t : ℝ) : HasDerivAt g (A * (cos (π * t) * π)) t := by
    simpa [g] using ((((hasDerivAt_id t).const_mul π).sin).const_mul A)
  have hD (t : ℝ) : deriv (fun x => a + m * x + g x) t = m + deriv g t := by
    have hm : HasDerivAt (fun x : ℝ => a + m * x) m t := by
      simpa using (((hasDerivAt_id t).const_mul m).const_add a)
    exact (hm.add (hg.differentiable one_ne_zero t).hasDerivAt).deriv
  have trig (f : ℝ → ℝ) (H : (∫ t in (0 : ℝ)..π, f t ^ 2) = π / 2) :
      (∫ t in (0 : ℝ)..1, f (π * t) ^ 2) = 1 / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t => f t ^ 2) pi_ne_zero]
    simp [H, smul_eq_mul]; field_simp
  have hs := trig sin (by simp [integral_sin_sq])
  have hc := trig cos (by simp [integral_cos_sq])
  constructor
  · change (∫ t in (0 : ℝ)..1, deriv (fun x => a + m * x + g x) t ^ 2) = _
    simp_rw [hD]; rw [energy_split hg (by simp [g])]
    simp_rw [(hd _).deriv, show ∀ v : ℝ, (A * (v * π)) ^ 2 = (A ^ 2 * π ^ 2) * v ^ 2 by
      intro v; ring]
    rw [intervalIntegral.integral_const_mul, hc]; ring
  · simp_rw [add_sub_cancel_left, mul_pow]
    rw [intervalIntegral.integral_const_mul, hs]; ring

/-- **Exact range of interpolation errors for prescribed nodal values and energy budget.**
For a partition of $[0,1]$ with cell widths $w_i$ and largest width $h$, prescribe real nodal
values $d_i$ and a real Dirichlet energy budget $B$. Write
$E_0=\sum_i(d_{i+1}-d_i)^2/w_i$. Among continuous interpolants that are $C^1$ on each closed
cell (with a $C^1$ extension there), of energy at most $B$, the attainable squared $L^2$ errors
from the piecewise linear interpolant form exactly $[0,(h/\pi)^2(B-E_0)]$, interpreted as
empty if the upper endpoint is negative.

Source: proved here. -/
theorem nodalErrorRange_eq_Icc (B : ℝ) : nodalErrorRange P d B =
    Icc 0 ((P.mesh / π) ^ 2 * (B - ∑ i, (d i.succ - d i.castSucc) ^ 2 / width P i)) := by
  classical
  let m (i : Fin P.n) := d i.succ - d i.castSucc
  let C := (P.mesh / π) ^ 2
  have hC : 0 < C := sq_pos_of_pos (div_pos (P.mesh_pos_of_lt zero_lt_one) pi_pos)
  ext s
  constructor
  · rintro ⟨u, hu, hB, rfl⟩
    let J (i : Fin P.n) := ∫ t in (0 : ℝ)..1, (u i t - (d i.castSucc + m i * t)) ^ 2
    let K (i : Fin P.n) := ∫ t in (0 : ℝ)..1, deriv (u i) t ^ 2
    have hj i : 0 ≤ J i := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    have hlocal i : J i ≤ (1 / π) ^ 2 * (K i - m i ^ 2) :=
      defect_bound (hu i).1 (hu i).2.1 (hu i).2.2
    have hcell (i : Fin P.n) : width P i * J i ≤ C * ((K i - m i ^ 2) / width P i) := by
      have h := width_pos P i
      have hw := width_le_mesh P i
      have hdiff : 0 ≤ K i - m i ^ 2 := nonneg_of_mul_nonneg_right ((hj i).trans (hlocal i))
        (sq_pos_of_pos (one_div_pos.mpr pi_pos))
      have hc : (width P i) ^ 2 * (1 / π) ^ 2 ≤ C := by
        dsimp [C]; rw [← mul_pow]; apply pow_le_pow_left₀ (by positivity)
        simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hw pi_pos.le
      calc width P i * J i ≤ width P i * ((1 / π) ^ 2 * (K i - m i ^ 2)) :=
             mul_le_mul_of_nonneg_left (hlocal i) h.le
        _ = ((width P i) ^ 2 * (1 / π) ^ 2) * ((K i - m i ^ 2) / width P i) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (div_nonneg hdiff h.le)
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (width_pos P i).le (hj i)), ?_⟩
    calc ∑ i, width P i * J i ≤ ∑ i, C * ((K i - m i ^ 2) / width P i) :=
           Finset.sum_le_sum (fun i _ => hcell i)
      _ = C * ((∑ i, K i / width P i) - ∑ i, m i ^ 2 / width P i) := by
        simp_rw [sub_div]; rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hB _) hC.le
  · rintro ⟨hs, htop⟩
    have hn := (P.n_pos_of_lt zero_lt_one).ne'
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨(⟨0, Nat.pos_of_ne_zero hn⟩ : Fin P.n)⟩) (width P)
    have hw : P.mesh = width P j := by
      rw [Partition.mesh, dite_eq_right hn]
      exact hj
    have hwpos := width_pos P j
    let A := √(2 * s / width P j)
    have hA : A ^ 2 = 2 * s / width P j := Real.sq_sqrt (div_nonneg (by linarith) hwpos.le)
    let amp (i : Fin P.n) := if i = j then A else 0
    let u (i : Fin P.n) (t : ℝ) := d i.castSucc + m i * t + amp i * sin (π * t)
    refine ⟨u, fun i => ⟨by dsimp [u]; fun_prop, by simp [u], by simp [u, m]⟩, ?_, ?_⟩
    · have ek (i : Fin P.n) := (sine_profile (d i.castSucc) (m i) (amp i)).1
      change (∑ i, (∫ t in (0 : ℝ)..1, deriv (u i) t ^ 2) / width P i) ≤ B
      simp only [u, ek, add_div, Finset.sum_add_distrib]
      have es (i : Fin P.n) : (amp i) ^ 2 * π ^ 2 / 2 / width P i =
          if i = j then A ^ 2 * π ^ 2 / 2 / width P j else 0 := by
        split_ifs with e <;> simp [amp, *]
      simp_rw [es]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change s ≤ C * (B - ∑ i, m i ^ 2 / width P i) at htop
      have eq : A ^ 2 * π ^ 2 / 2 / width P j = s / C := by
        rw [hA]; dsimp [C]; rw [hw]; field_simp
      rw [eq]
      have he : s / C ≤ B - ∑ i, m i ^ 2 / width P i :=
        (div_le_iff₀ hC).mpr (by rwa [mul_comm])
      linarith
    · change s = ∑ i, width P i * ∫ t in (0 : ℝ)..1, (u i t - (d i.castSucc + m i * t)) ^ 2
      have ej (i : Fin P.n) := (sine_profile (d i.castSucc) (m i) (amp i)).2
      simp only [u, ej]
      have es (i : Fin P.n) : width P i * (amp i ^ 2 / 2) =
          if i = j then width P j * (A ^ 2 / 2) else 0 := by split_ifs with e <;> simp [amp, *]
      simp_rw [es]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hA]; field_simp

end MathlibExt.Analysis.ODE.FiniteElement1D
