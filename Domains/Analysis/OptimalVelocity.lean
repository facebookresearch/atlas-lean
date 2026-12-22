/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Transport.OptimalVelocity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Ring-road Optimal Velocity instability

The definitions `MathlibExt.Analysis.ODE.OptimalVelocityWanted.modeRoot`,
`MathlibExt.Analysis.ODE.OptimalVelocityWanted.modeUnstable`, and
`MathlibExt.Analysis.ODE.OptimalVelocityWanted.ringUnstable` describe characteristic roots,
modal instability, and instability on the fixed-length tangent space.

## Main results

`MathlibExt.Analysis.ODE.OptimalVelocityWanted.ring_road_optimal_velocity_instability`
proves the equilibrium, linearization, Fourier-mode thresholds, and large-ring limit for
positive road length `L` and sensitivity `α`, at least three vehicles, `vmax ≥ 0`,
and an optimal-velocity function that is continuously differentiable, nondecreasing, and takes
values in `[0, vmax]` on positive headways.

## References

- M. Bando, K. Hasebe, A. Nakayama, A. Shibata and Y. Sugiyama, Dynamical model of traffic
  congestion and numerical simulation, *Physical Review E* 51 (1995), 1035–1042.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.ODE.OptimalVelocityWanted

def modeRoot (N : ℕ) (α β : ℝ) (k : ℕ) (μ : ℂ) : Prop :=
  μ ^ 2 + (α : ℂ) * μ - (α : ℂ) * (β : ℂ) *
    (Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1) = 0

def modeUnstable (N : ℕ) (α β : ℝ) (k : ℕ) : Prop :=
  ∃ μ : ℂ, modeRoot N α β k μ ∧ 0 < μ.re

def ringUnstable (N : ℕ) (α β : ℝ) : Prop :=
  ∃ μ : ℂ, ∃ z : (Fin N → ℂ) × (Fin N → ℂ),
    z ≠ 0 ∧ (∑ i, z.1 i) = 0 ∧
      linearizedField N (α : ℂ) (β : ℂ) z = μ • z ∧ 0 < μ.re

private lemma fourierMode_as_pow (N k : ℕ) (j : Fin N) :
    fourierMode N k j =
      Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) ^ (j : ℕ) := by
  rw [fourierMode, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma phase_pow (N k : ℕ) (hN : N ≠ 0) :
    Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) ^ N = 1 := by
  rw [← Complex.exp_nat_mul]
  convert Complex.exp_nat_mul_two_pi_mul_I k using 1
  congr 1
  push_cast
  field_simp

private lemma phase_ne_one (N k : ℕ) (hk : 1 ≤ k) (hkN : k < N) :
    Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 1 := by
  have hN : N ≠ 0 := by omega
  have heq : (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
      2 * Real.pi * Complex.I * (k : ℂ) / (N : ℂ) := by
    push_cast
    ring
  intro h
  have hdiv := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := k) (N := N) hN).mp
    (by convert h using 1; rw [heq])
  exact Nat.not_dvd_of_pos_of_lt (by omega) hkN hdiv

private lemma fourierMode_sum (N k : ℕ) (hk : 1 ≤ k) (hkN : k < N) :
    (∑ j, fourierMode N k j) = 0 := by
  let q := Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hq : q ≠ 1 := phase_ne_one N k hk hkN
  have hp : q ^ N = 1 := phase_pow N k (by omega)
  simp_rw [fourierMode_as_pow]
  change (∑ j : Fin N, q ^ (j : ℕ)) = 0
  rw [Fin.sum_univ_eq_sum_range]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hq)
  simpa [hp] using geom_sum_mul q N

private lemma pow_finRotate (N : ℕ) (q : ℂ) (hq : q ^ N = 1) (j : Fin N) :
    q ^ ((finRotate N j : Fin N) : ℕ) = q * q ^ (j : ℕ) := by
  cases N with
  | zero => exact j.elim0
  | succ n =>
    by_cases hj : j = Fin.last n
    · subst j
      simp only [finRotate_last, Fin.val_zero, pow_zero, Fin.val_last]
      simpa only [pow_succ, mul_comm] using hq.symm
    · rw [coe_finRotate_of_ne_last hj, pow_succ, mul_comm]

private lemma fourierMode_rotate (N k : ℕ) (hN : N ≠ 0) (j : Fin N) :
    fourierMode N k (finRotate N j) =
      Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
        fourierMode N k j := by
  simp only [fourierMode_as_pow]
  exact pow_finRotate N _ (phase_pow N k hN) j

private lemma modal_eigen_iff (N k : ℕ) (hN : N ≠ 0) (α β μ a b : ℂ) :
    linearizedField N α β
      (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j) =
      μ • (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j) ↔
    b * (Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1) =
      μ * a ∧ α * (β * a - b) = μ * b := by
  let : NeZero N := ⟨hN⟩
  constructor
  · intro he
    have h1 := congrArg (fun z : (Fin N → ℂ) × (Fin N → ℂ) => z.1 0) he
    have h2 := congrArg (fun z : (Fin N → ℂ) × (Fin N → ℂ) => z.2 0) he
    have hf : fourierMode N k (0 : Fin N) = 1 := by simp [fourierMode]
    rw [show (linearizedField N α β
      (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j)).1 0 =
      b * fourierMode N k (finRotate N 0) - b * fourierMode N k 0 from rfl,
      fourierMode_rotate N k hN, hf] at h1
    simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, hf, mul_one] at h1
    refine ⟨?_, ?_⟩
    · linear_combination h1
    · simpa only [linearizedField, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        hf, mul_one] using h2
  · rintro ⟨h1, h2⟩
    apply Prod.ext
    · ext j
      change b * fourierMode N k (finRotate N j) - b * fourierMode N k j =
        μ * (a * fourierMode N k j)
      rw [fourierMode_rotate N k hN]
      linear_combination h1 * fourierMode N k j
    · ext j
      change α * (β * (a * fourierMode N k j) - b * fourierMode N k j) =
        μ * (b * fourierMode N k j)
      linear_combination h2 * fourierMode N k j

private lemma root_iff_modal_eigen (N k : ℕ) (hk : 1 ≤ k) (hkN : k < N)
    (α β : ℝ) (μ : ℂ) :
    modeRoot N α β k μ ↔
      ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
        linearizedField N (α : ℂ) (β : ℂ)
          (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j) =
        μ • (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j) := by
  let q := Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hq : q - 1 ≠ 0 := sub_ne_zero.mpr (phase_ne_one N k hk hkN)
  have hN : N ≠ 0 := by omega
  constructor
  · intro hroot
    refine ⟨q - 1, μ, Or.inl hq, (modal_eigen_iff N k hN _ _ _ _ _).mpr ⟨rfl, ?_⟩⟩
    change μ ^ 2 + (α : ℂ) * μ - (α : ℂ) * (β : ℂ) * (q - 1) = 0 at hroot
    linear_combination -hroot
  · rintro ⟨a, b, hab, he⟩
    obtain ⟨h1, h2⟩ := (modal_eigen_iff N k hN _ _ _ _ _).mp he
    change b * (q - 1) = μ * a at h1
    have ha : a ≠ 0 := by
      intro ha
      have hb : b = 0 := (mul_eq_zero.mp (by simpa [ha] using h1)).resolve_right hq
      exact hab.elim (fun h => h ha) (fun h => h hb)
    apply (mul_eq_zero.mp ?_).resolve_right ha
    change (μ ^ 2 + (α : ℂ) * μ - (α : ℂ) * (β : ℂ) * (q - 1)) * a = 0
    linear_combination -(q - 1) * h2 - μ * h1 - (α : ℂ) * h1

private lemma unstable_mode_gives_ring (N k : ℕ) (hk : 1 ≤ k) (hkN : k < N)
    (α β : ℝ) (hu : modeUnstable N α β k) : ringUnstable N α β := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨μ, hroot, hμ⟩ := hu
  obtain ⟨a, b, hab, he⟩ := (root_iff_modal_eigen N k hk hkN α β μ).mp hroot
  refine ⟨μ, (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j),
    ?_, ?_, he, hμ⟩
  · intro hz
    have h1 := congrArg (fun z : (Fin N → ℂ) × (Fin N → ℂ) => z.1 0) hz
    have h2 := congrArg (fun z : (Fin N → ℂ) × (Fin N → ℂ) => z.2 0) hz
    simp only [fourierMode, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
      mul_zero, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
      Prod.fst_zero, Pi.zero_apply, Prod.snd_zero] at h1 h2
    exact hab.elim (fun h => h h1) (fun h => h h2)
  · rw [← Finset.mul_sum, fourierMode_sum N k hk hkN, mul_zero]

private lemma mode_quotient (N k : ℕ) (α β : ℝ)
    (hc : Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ≠ 0)
    (hmode : modeUnstable N α β k ↔
      α < 2 * β * Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2) :
    modeUnstable N α β k ↔
      α / (2 * Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2) < β := by
  rw [hmode, div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_ne_zero hc))]
  ring_nf

private lemma midpoint_not_unstable (N : ℕ) (hN : 0 < N) (hEven : Even N)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) : ¬ modeUnstable N α β (N / 2) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hhalf : 2 * ((N / 2 : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' hEven.two_dvd
  have hang : 2 * Real.pi * ((N / 2 : ℕ) : ℝ) / (N : ℝ) = Real.pi := by
    apply (div_eq_iff hNr).mpr
    nlinarith [congrArg (fun x : ℝ => Real.pi * x) hhalf]
  rintro ⟨μ, hroot, hμ⟩
  unfold modeRoot at hroot
  rw [hang, Complex.exp_pi_mul_I] at hroot
  have him := congrArg Complex.im hroot
  have hre := congrArg Complex.re hroot
  simp only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.zero_re, Complex.zero_im] at him hre
  have hy : μ.im = 0 := by
    have he : (2 * μ.re + α) * μ.im = 0 := by nlinarith [him]
    exact (mul_eq_zero.mp he).resolve_left (ne_of_gt (by linarith))
  rw [hy] at hre
  nlinarith [mul_nonneg hα.le hβ, mul_pos hα hμ]

private lemma rotated_power (N : ℕ) (hN : N ≠ 0) (w : Fin N → ℂ) (q : ℂ)
    (hw : ∀ j, w (finRotate N j) = q * w j) (j : Fin N) :
    q ^ N * w j = w j := by
  let : NeZero N := ⟨hN⟩
  have hi (m : ℕ) : (finRotate N)^[m] j = j + Fin.ofNat N m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, finRotate_apply]
      apply Fin.ext
      simp [Fin.val_add, Nat.add_assoc]
  have he (m : ℕ) : w ((finRotate N)^[m] j) = q ^ m * w j := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', hw, ih, pow_succ]; ring
  simpa [hi] using (he N).symm

private lemma unstable_ring_gives_mode (N : ℕ) (hN : 0 < N)
    (α β : ℝ) (hα : 0 < α) (hu : ringUnstable N α β) :
    ∃ k : ℕ, 1 ≤ k ∧ k < N ∧ modeUnstable N α β k := by
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨μ, z, hz, _, he, hμ⟩ := hu
  have hμ0 : μ ≠ 0 := by intro h; simp [h] at hμ
  have hμα : μ + (α : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  have h1 (j : Fin N) : z.2 (finRotate N j) - z.2 j = μ * z.1 j :=
    congrArg (fun z : (Fin N → ℂ) × (Fin N → ℂ) => z.1 j) he
  have h2 (j : Fin N) : (α : ℂ) * ((β : ℂ) * z.1 j - z.2 j) = μ * z.2 j :=
    congrArg (fun z : (Fin N → ℂ) × (Fin N → ℂ) => z.2 j) he
  have hw : ∃ j, z.2 j ≠ 0 := by
    by_contra! h
    apply hz
    apply Prod.ext
    · ext j
      exact (mul_eq_zero.mp (by simpa [h] using (h1 j).symm)).resolve_left hμ0
    · ext j
      exact h j
  obtain ⟨j, hj⟩ := hw
  have hab : (α : ℂ) * (β : ℂ) ≠ 0 := by
    intro hab
    have ht : μ * (μ + (α : ℂ)) * z.2 j = 0 := by
      linear_combination -(α : ℂ) * (β : ℂ) * h1 j - μ * h2 j +
        (z.2 (finRotate N j) - z.2 j) * hab
    exact mul_ne_zero (mul_ne_zero hμ0 hμα) hj ht
  let q : ℂ := 1 + (μ ^ 2 + (α : ℂ) * μ) / ((α : ℂ) * (β : ℂ))
  have hwq (i : Fin N) : z.2 (finRotate N i) = q * z.2 i := by
    dsimp [q]
    field_simp [(mul_ne_zero_iff.mp hab).1, (mul_ne_zero_iff.mp hab).2]
    linear_combination (α : ℂ) * (β : ℂ) * h1 i + μ * h2 i
  have hqN : q ^ N = 1 := by
    apply (mul_right_cancel₀ hj)
    simpa only [one_mul] using rotated_power N (Nat.ne_of_gt hN) z.2 q hwq j
  obtain ⟨k, hkN, hk⟩ := (Complex.isPrimitiveRoot_exp N (Nat.ne_of_gt hN)).eq_pow_of_pow_eq_one hqN
  have hkq : Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) = q := by
    rw [← hk, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hroot : modeRoot N α β k μ := by
    unfold modeRoot
    rw [hkq]
    dsimp [q]
    field_simp [(mul_ne_zero_iff.mp hab).1, (mul_ne_zero_iff.mp hab).2]
    ring
  have hkpos : 1 ≤ k := by
    by_contra! hk0
    have hk0 : k = 0 := by omega
    subst k
    simp only [modeRoot, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, sub_self, sub_zero] at hroot
    have hp : μ * (μ + (α : ℂ)) = 0 := by linear_combination hroot
    exact mul_ne_zero hμ0 hμα hp
  exact ⟨k, hkpos, hkN, μ, hroot, hμ⟩

private lemma quadratic_growth (α : ℝ) (c : ℂ) (hα : 0 < α) :
    (∃ μ : ℂ, μ ^ 2 + (α : ℂ) * μ - c = 0 ∧ 0 < μ.re) ↔
      2 * α ^ 2 < ‖(α : ℂ) ^ 2 + 4 * c‖ + ((α : ℂ) ^ 2 + 4 * c).re := by
  let D : ℂ := (α : ℂ) ^ 2 + 4 * c
  constructor
  · rintro ⟨μ, hroot, hμ⟩
    let s : ℂ := 2 * μ + (α : ℂ)
    have hs : s ^ 2 = D := by dsimp [s, D]; linear_combination 4 * hroot
    have hn : ‖D‖ = s.re ^ 2 + s.im ^ 2 := by
      rw [← hs, norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hr : D.re = s.re ^ 2 - s.im ^ 2 := by
      rw [← hs]
      simp only [pow_two, Complex.mul_re]
    have hsr : α < s.re := by dsimp [s]; norm_num; linarith
    change 2 * α ^ 2 < ‖D‖ + D.re
    rw [hn, hr]
    nlinarith
  · intro hD
    let s : ℂ := D ^ (2⁻¹ : ℂ)
    have hs : s ^ 2 = D := by simp [s]
    have hsr : α < s.re := by
      dsimp [s]
      rw [Complex.cpow_inv_two_re, Real.lt_sqrt hα.le]
      change 2 * α ^ 2 < ‖D‖ + D.re at hD
      linarith
    refine ⟨(s - (α : ℂ)) / 2, ?_, ?_⟩
    · dsimp [D] at hs
      linear_combination hs / 4
    · norm_num [Complex.div_re, Complex.sub_re] at *
      linarith

private lemma quadratic_unit_growth (α β : ℝ) (q : ℂ) (hα : 0 < α)
    (hβ : 0 ≤ β) (hq : ‖q‖ = 1) (hc : q.re < 1) :
    (∃ μ : ℂ, μ ^ 2 + (α : ℂ) * μ - (α : ℂ) * (β : ℂ) * (q - 1) = 0 ∧ 0 < μ.re) ↔
      α < β * (1 + q.re) := by
  rw [quadratic_growth α _ hα]
  let D : ℂ := (α : ℂ) ^ 2 + 4 * ((α : ℂ) * (β : ℂ) * (q - 1))
  have hDre : D.re = α ^ 2 + 4 * α * β * (q.re - 1) := by
    dsimp [D]
    norm_num [pow_two, Complex.mul_re, Complex.sub_re]
    ring
  have hDim : D.im = 4 * α * β * q.im := by
    dsimp [D]
    norm_num [pow_two, Complex.mul_im, Complex.mul_re, Complex.sub_im]
    ring
  have hunit : q.re ^ 2 + q.im ^ 2 = 1 := by
    have hn := Complex.normSq_eq_norm_sq q
    rw [hq, Complex.normSq_apply] at hn
    nlinarith
  let A : ℝ := α ^ 2 + 4 * α * β * (1 - q.re)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hid : ‖D‖ ^ 2 - A ^ 2 =
      (16 * α ^ 2 * β * (1 - q.re)) * (β * (1 + q.re) - α) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hDre, hDim]
    dsimp [A]
    linear_combination 16 * α ^ 2 * β ^ 2 * hunit
  change 2 * α ^ 2 < ‖D‖ + D.re ↔ _
  have heq : 2 * α ^ 2 < ‖D‖ + D.re ↔ A < ‖D‖ := by
    rw [hDre]
    dsimp [A]
    constructor <;> intro h <;> nlinarith
  rw [heq, ← sq_lt_sq₀ hA (norm_nonneg D), ← sub_pos, hid]
  by_cases hb : β = 0
  · simp [hb, not_lt_of_ge (le_of_lt hα)]
  · have hbpos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hb)
    have hp : 0 < 16 * α ^ 2 * β * (1 - q.re) := by positivity
    rw [mul_pos_iff_of_pos_left hp, sub_pos]

private lemma mode_criterion (N k : ℕ) (hk : 1 ≤ k) (hkN : k < N)
    (α β : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) :
    modeUnstable N α β k ↔ α < 2 * β * Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2 := by
  let q := Complex.exp (((2 * Real.pi * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)
  have hq : ‖q‖ = 1 := by simp [q, Complex.norm_exp]
  have hqr : q.re < 1 := by
    apply lt_of_le_of_ne (by simpa only [hq] using Complex.re_le_norm q)
    intro hqr
    apply phase_ne_one N k hk hkN
    change q = 1
    apply Complex.ext
    · simpa only [Complex.one_re] using hqr
    · have hn := Complex.normSq_eq_norm_sq q
      rw [hq, Complex.normSq_apply, hqr] at hn
      simp only [Complex.one_im]
      nlinarith
  have hqcos : q.re = Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
    exact Complex.exp_ofReal_mul_I_re _
  have h := quadratic_unit_growth α β q hα hβ hq hqr
  rw [hqcos, show 2 * Real.pi * (k : ℝ) / (N : ℝ) =
    2 * (Real.pi * (k : ℝ) / (N : ℝ)) by ring, Real.cos_two_mul] at h
  change (∃ μ : ℂ, μ ^ 2 + (α : ℂ) * μ - (α : ℂ) * (β : ℂ) * (q - 1) = 0 ∧
    0 < μ.re) ↔ _
  have heq : β * (1 + (2 * Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2 - 1)) =
      2 * β * Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2 := by ring
  rw [heq] at h
  exact h

private lemma first_cos_pos (N : ℕ) (hN : 3 ≤ N) : 0 < Real.cos (Real.pi / (N : ℝ)) := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos (by linarith)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [Real.pi_pos]
  · apply (div_lt_iff₀ (by linarith : (0 : ℝ) < (N : ℝ))).mpr
    nlinarith [Real.pi_pos]

private lemma mode_cos_sq_le_first (N k : ℕ) (hN : 3 ≤ N) (hk : 1 ≤ k) (hkN : k < N) :
    Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ^ 2 ≤ Real.cos (Real.pi / (N : ℝ)) ^ 2 := by
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkNr : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkN)
  have ha : Real.pi / (N : ℝ) ≤ Real.pi * (k : ℝ) / (N : ℝ) := by
    apply (div_le_div_iff_of_pos_right hNpos).mpr
    nlinarith [Real.pi_pos]
  have hb : Real.pi / (N : ℝ) ≤ Real.pi - Real.pi * (k : ℝ) / (N : ℝ) := by
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hNpos]
    nlinarith [Real.pi_pos]
  have hθ : 0 ≤ Real.pi * (k : ℝ) / (N : ℝ) := by positivity
  have hθπ : Real.pi * (k : ℝ) / (N : ℝ) ≤ Real.pi := by
    linarith [div_pos Real.pi_pos hNpos]
  have hu := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hθπ ha
  have hl := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith : Real.pi - Real.pi * (k : ℝ) / (N : ℝ) ≤ Real.pi) hb
  rw [Real.cos_pi_sub] at hl
  have habs : |Real.cos (Real.pi * (k : ℝ) / (N : ℝ))| ≤ Real.cos (Real.pi / (N : ℝ)) :=
    abs_le.mpr ⟨by linarith, hu⟩
  have hs := (sq_le_sq₀ (abs_nonneg _) (first_cos_pos N hN).le).mpr habs
  simpa only [sq_abs] using hs

private lemma ring_threshold (N : ℕ) (hN : 3 ≤ N) (α β : ℝ) (hα : 0 < α) (hβ : 0 ≤ β) :
    ringUnstable N α β ↔ α / (2 * Real.cos (Real.pi / (N : ℝ)) ^ 2) < β := by
  have hfirst := mode_criterion N 1 (by decide) (by omega) α β hα hβ
  have hquot := mode_quotient N 1 α β (by simpa using (first_cos_pos N hN).ne') hfirst
  simp only [Nat.cast_one, mul_one] at hquot
  constructor
  · intro hu
    obtain ⟨k, hk, hkN, hkhu⟩ := unstable_ring_gives_mode N (by omega) α β hα hu
    have hm := (mode_criterion N k hk hkN α β hα hβ).mp hkhu
    apply hquot.mp
    apply hfirst.mpr
    simp only [Nat.cast_one, mul_one]
    exact lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left (mode_cos_sq_le_first N k hN hk hkN)
      (mul_nonneg (by norm_num) hβ))
  · intro ht
    exact unstable_mode_gives_ring N 1 (by decide) (by omega) α β (hquot.mpr ht)

private noncomputable def fieldDerivative (N : ℕ) (α β : ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) →L[ℝ] ((Fin N → ℝ) × (Fin N → ℝ)) :=
  (ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) (finRotate N i)).comp
      (ContinuousLinearMap.snd ℝ _ _) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).comp
      (ContinuousLinearMap.snd ℝ _ _)).prod
  (ContinuousLinearMap.pi fun i => α •
    (β • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ _) -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ _ _)))

private lemma fieldDerivative_apply (N : ℕ) (α β : ℝ)
    (y : (Fin N → ℝ) × (Fin N → ℝ)) :
    fieldDerivative N α β y = linearizedField N α β y := by
  rfl

private lemma field_hasFDerivAt (N : ℕ) (α h : ℝ) (V : ℝ → ℝ)
    (hV : DifferentiableAt ℝ V h) :
    HasFDerivAt (ovField N α V) (fieldDerivative N α (deriv V h))
      (fun _ => h, fun _ => V h) := by
  let z : (Fin N → ℝ) × (Fin N → ℝ) := (fun _ => h, fun _ => V h)
  have hf (i : Fin N) := (hasFDerivAt_apply i z.1).comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hs (i : Fin N) := (hasFDerivAt_apply i z.2).comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hhead := hasFDerivAt_pi.mpr (fun i => (hs (finRotate N i)).sub (hs i))
  have hvel := hasFDerivAt_pi.mpr (fun i =>
    ((hV.hasDerivAt.hasFDerivAt.comp z (hf i)).sub (hs i)).const_mul α)
  convert hhead.prodMk hvel using 1 <;>
    ext y i <;> simp [ovField, fieldDerivative, mul_comm]

private lemma threshold_tendsto (α : ℝ) :
    Tendsto (fun M : ℕ => α / (2 * (Real.cos (Real.pi / (M : ℝ))) ^ 2))
      atTop (𝓝 (α / 2)) := by
  have hangle : Tendsto (fun M : ℕ => Real.pi / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat Real.pi
  have hcos := Real.continuous_cos.continuousAt.tendsto.comp hangle
  have hden : Tendsto (fun M : ℕ => 2 * Real.cos (Real.pi / (M : ℝ)) ^ 2)
      atTop (𝓝 (2 * Real.cos 0 ^ 2)) := tendsto_const_nhds.mul (hcos.pow 2)
  convert tendsto_const_nhds.div hden
    (by norm_num : (2 : ℝ) * Real.cos 0 ^ 2 ≠ 0) using 1;
    simp [Real.cos_zero]

/-- **Ring-road Optimal Velocity model and linear string-instability onset.** For `N ≥ 3`,
`L > 0`, `α > 0`, `vmax ≥ 0`, and a nondecreasing `C¹` optimal-velocity function on positive
headways
with values in `[0, vmax]`, the uniform flow has spacing `hstar = L / N` and speed
`vstar = V hstar`. In headway and velocity coordinates the OV equations are `ovField`,
with cyclic successor `finRotate N`; the positive headways sum to `L`. At every state `z`,
`∑ i, (ovField N α V z).1 i = 0`. The uniform flow is a relative equilibrium in positions
and an equilibrium in these coordinates.

Its derivative is `linearizedField N α β`, where `β = deriv V hstar ≥ 0`. Nonzero Fourier
modes have zero total headway deviation, and their eigenvalues are exactly the roots of
`μ² + α μ - α β (exp(2π i k / N) - 1) = 0`. Mode `k` has a root with positive real part
exactly when `2 β cos²(π k / N) > α`. The quotient formulation requires a nonzero cosine;
the midpoint mode of an even ring never has positive growth. The ring's linearization
on the fixed-length tangent space is unstable exactly when some nonzero mode is unstable,
equivalently when `β > α / (2 cos²(π / N))`.

The threshold tends to `α / 2` as the vehicle count grows. For fixed slope `β > α / 2`,
every sufficiently large vehicle count `M` has `3 ≤ M`, `modeUnstable M α β 1` and
`ringUnstable M α β`; this comparison keeps the headway fixed (and scales the road length),
rather than varying `V'(L / N)` at fixed `L`.
Instability here means a positive-real-part eigenvalue, without a claim of nonlinear wave
existence or asymptotic stability at threshold equality.

Source: M. Bando et al., *Physical Review E* 51 (1995), 1035–1042, Sections II–III,
equation (3.7), https://doi.org/10.1103/PhysRevE.51.1035. -/
public theorem ring_road_optimal_velocity_instability (N : ℕ) (hN : 3 ≤ N)
    (L α vmax : ℝ) (hL : 0 < L) (hα : 0 < α) (hvmax : 0 ≤ vmax)
    (V : ℝ → ℝ) (hV : ContDiffOn ℝ 1 V (Ioi 0))
    (hmono : MonotoneOn V (Ioi 0)) (hrange : ∀ h ∈ Ioi 0, V h ∈ Icc 0 vmax) :
    let hstar : ℝ := L / (N : ℝ)
    let vstar : ℝ := V hstar
    let β : ℝ := deriv V hstar
    let zstar : (Fin N → ℝ) × (Fin N → ℝ) :=
      (fun _ => hstar, fun _ => vstar)
    0 < hstar ∧ vstar ∈ Icc 0 vmax ∧ (∑ i, zstar.1 i) = L ∧
    ovField N α V zstar = 0 ∧
    (∀ z : (Fin N → ℝ) × (Fin N → ℝ), (∑ i, (ovField N α V z).1 i) = 0) ∧
    0 ≤ β ∧ DifferentiableAt ℝ (ovField N α V) zstar ∧
    (∀ y : (Fin N → ℝ) × (Fin N → ℝ),
      fderiv ℝ (ovField N α V) zstar y = linearizedField N α β y) ∧
    (∀ k : ℕ, 1 ≤ k → k < N →
      (∑ j, fourierMode N k j) = 0 ∧
      (∀ μ : ℂ, modeRoot N α β k μ ↔
        ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
          linearizedField N (α : ℂ) (β : ℂ)
            (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j) =
          μ • (fun j => a * fourierMode N k j, fun j => b * fourierMode N k j)) ∧
      (modeUnstable N α β k ↔ α < 2 * β * (Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2) ∧
      (Real.cos (Real.pi * (k : ℝ) / (N : ℝ)) ≠ 0 →
        (modeUnstable N α β k ↔
          α / (2 * (Real.cos (Real.pi * (k : ℝ) / (N : ℝ))) ^ 2) < β))) ∧
    (Even N → ¬ modeUnstable N α β (N / 2)) ∧
    (ringUnstable N α β ↔ ∃ k : ℕ, 1 ≤ k ∧ k < N ∧ modeUnstable N α β k) ∧
    (ringUnstable N α β ↔ α / (2 * (Real.cos (Real.pi / (N : ℝ))) ^ 2) < β) ∧
    Tendsto (fun M : ℕ => α / (2 * (Real.cos (Real.pi / (M : ℝ))) ^ 2))
      atTop (𝓝 (α / 2)) ∧
    (α / 2 < β → ∀ᶠ M : ℕ in atTop,
      3 ≤ M ∧ modeUnstable M α β 1 ∧ ringUnstable M α β)
    := by
  dsimp only
  have hNpos : 0 < N := lt_of_lt_of_le (by decide : 0 < 3) hN
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hh : 0 < L / (N : ℝ) := div_pos hL hNr
  have hdiff : DifferentiableAt ℝ V (L / (N : ℝ)) :=
    (hV.differentiableOn_one _ hh).differentiableAt (isOpen_Ioi.mem_nhds hh)
  have hd := field_hasFDerivAt N α (L / (N : ℝ)) V hdiff
  have hvstar := hrange _ hh
  have hβ : 0 ≤ deriv V (L / (N : ℝ)) := by
    rw [← derivWithin_of_isOpen isOpen_Ioi hh]
    exact hmono.derivWithin_nonneg
  refine ⟨hh, ⟨hvstar.1, (le_max_right 0 _).trans (max_le hvmax hvstar.2)⟩,
    ?_, ?_, ?_, hβ, hd.differentiableAt, ?_,
    ?_, ?_, ?_, ?_, threshold_tendsto α, ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ L (ne_of_gt hNr)
  · ext i <;> simp [ovField]
  · intro z
    simp only [ovField, Finset.sum_sub_distrib, Equiv.sum_comp, sub_self]
  · intro y
    rw [hd.fderiv]
    exact fieldDerivative_apply N α _ y
  · intro k hk hkN
    refine ⟨fourierMode_sum N k hk hkN, root_iff_modal_eigen N k hk hkN α _, ?_, ?_⟩
    · exact mode_criterion N k hk hkN α _ hα
        hβ
    · intro hc
      apply mode_quotient N k α _ hc
      exact mode_criterion N k hk hkN α _ hα
        hβ
  · intro heven
    exact midpoint_not_unstable N hNpos heven α _ hα
      hβ
  · constructor
    · exact unstable_ring_gives_mode N hNpos α _ hα
    · rintro ⟨k, hk, hkN, hu⟩
      exact unstable_mode_gives_ring N k hk hkN α _ hu
  · exact ring_threshold N hN α _ hα
      hβ
  · intro hlarge
    filter_upwards [eventually_ge_atTop 3, (threshold_tendsto α).eventually_lt_const hlarge]
      with M hM ht
    have hm := mode_criterion M 1 (by decide) (by omega) α _ hα hβ
    have hq := mode_quotient M 1 α _ (by simpa using (first_cos_pos M hM).ne') hm
    simp only [Nat.cast_one, mul_one] at hq
    exact ⟨hM, hq.mpr ht, unstable_mode_gives_ring M 1 (by decide) (by omega) α _ (hq.mpr ht)⟩

end MathlibExt.Analysis.ODE.OptimalVelocityWanted
