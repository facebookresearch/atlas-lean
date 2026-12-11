/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.InformationTheory.LogSum
public import PhyslibExt.Chemistry.FiniteEnsembles

/-!
# Tightly coupled periodic stepping molecular motor

The periodic lattice generator, stationary laws, resistance weights and their partition function,
and the single-state cumulant rate and diffusivity. The theorem assumes positive rates on a
nonempty period, positive step length, chemical free energy and inverse temperature, and local
detailed balance `∏ j, u F j / w F j = exp (β * (Δμ - F * d))` at every load `F`.
The theorem gives the stationary law, exact drift and stall criteria, and single-state randomness
and efficiency.

Sources: B. Derrida, "Velocity and diffusion constant of a periodic one-dimensional
hopping model", Journal of Statistical Physics 31 (1983), 433–450, Sec. 2,
https://doi.org/10.1007/BF01019492; M. E. Fisher and A. B. Kolomeisky, "The force
exerted by a molecular motor", PNAS 96 (1999), 6597–6602, Eqs. (1)–(9), (16)–(19),
(A1)–(A2), https://doi.org/10.1073/pnas.96.12.6597.
-/

@[expose] public section

namespace WantedExt.Biology.TightlyCoupledPeriodicMotorWanted

open scoped BigOperators

/-- Generator of the periodic nearest-neighbour chain on the integer lattice.
The physical position of lattice site `z` is `d * z / N`. -/
noncomputable def motorGenerator {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (f : ℤ → ℝ) (z : ℤ) : ℝ :=
  u (Fin.intCast z) * (f (z + 1) - f z) +
    w (Fin.intCast z) * (f (z - 1) - f z)

/-- Normalized stationary law of the internal state, with both jump directions
retained even when their destinations coincide modulo `N`. -/
def IsStationary {N : ℕ} [NeZero N] (u w p : Fin N → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
    ∀ j, p (j - 1) * u (j - 1) + p (j + 1) * w (j + 1) =
      p j * (u j + w j)

/-- Steady drift: the stationary mean of the generator applied to physical position.
A complete cycle of `N` lattice jumps has displacement `d`. -/
noncomputable def motorVelocity {N : ℕ} [NeZero N] (d : ℝ)
    (u w p : Fin N → ℝ) : ℝ :=
  ∑ j, p j * motorGenerator u w (fun z => d * (z : ℝ) / (N : ℝ)) (j : ℕ)

/-- Derrida resistance weight `r j = (1 / u j) * (1 + ∑ k ∈ [1, N - 1], ∏ i ∈ [1, k],
w (j + i) / u (j + i))`; all internal-state indices are reduced modulo `N`. -/
noncomputable def resistance {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (j : Fin N) : ℝ :=
  (1 / u j) * (1 + ∑ k ∈ Finset.Icc 1 (N - 1),
    ∏ i ∈ Finset.Icc 1 k, w (j + Fin.ofNat N i) / u (j + Fin.ofNat N i))

/-- Normalizer expressed using the finite-system partition function at inverse
temperature one and auxiliary energies `-log rⱼ`. -/
noncomputable def resistancePartition {N : ℕ} [NeZero N] (u w : Fin N → ℝ) : ℝ :=
  Chemistry.FiniteEnsembles.partitionFunction (fun j => -Real.log (resistance u w j)) 1

/-- Cumulant generating rate of displacement for the single-state jump process:
independent forward and backward Poisson jumps of physical lengths `d` and `-d`. -/
noncomputable def singleStateCumulantRate (d u w q : ℝ) : ℝ :=
  u * (Real.exp (d * q) - 1) + w * (Real.exp (-d * q) - 1)

/-- Half the variance growth rate, obtained from the second displacement cumulant. -/
noncomputable def singleStateDiffusivity (d u w : ℝ) : ℝ :=
  deriv (deriv (singleStateCumulantRate d u w)) 0 / 2

private lemma resistance_pos {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (hw : ∀ j, 0 < w j) (j : Fin N) :
    0 < resistance u w j := by
  have hs : 0 ≤ ∑ k ∈ Finset.Icc 1 (N - 1),
      ∏ i ∈ Finset.Icc 1 k, w (j + Fin.ofNat N i) / u (j + Fin.ofNat N i) :=
    Finset.sum_nonneg fun k _ => Finset.prod_nonneg fun i _ =>
      (div_pos (hw _) (hu _)).le
  exact mul_pos (one_div_pos.mpr (hu j)) (by linarith)

private lemma resistance_sum_pos {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (hw : ∀ j, 0 < w j) :
    0 < ∑ j, resistance u w j :=
  Finset.sum_pos (fun j _ => resistance_pos u w hu hw j) Finset.univ_nonempty

private lemma resistance_partition_eq {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (hw : ∀ j, 0 < w j) :
    resistancePartition u w = ∑ j, resistance u w j := by
  unfold resistancePartition Chemistry.FiniteEnsembles.partitionFunction
  apply Finset.sum_congr rfl
  intro j _
  simpa using Real.exp_log (resistance_pos u w hu hw j)

open Fin.NatCast in
private noncomputable def cycleProduct {N : ℕ} [NeZero N]
    (q : Fin N → ℝ) (j : Fin N) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, q (j + (↑(i + 1) : Fin N))

open Fin.NatCast in
private lemma cycleProduct_succ {N : ℕ} [NeZero N] (q : Fin N → ℝ)
    (j : Fin N) (k : ℕ) :
    cycleProduct q j (k + 1) = q (j + 1) * cycleProduct q (j + 1) k := by
  unfold cycleProduct
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, zero_add]
  simp only [add_comm, add_left_comm]
  exact mul_comm _ _

open Fin.NatCast in
private lemma cycleProduct_period {N : ℕ} [NeZero N] (q : Fin N → ℝ)
    (j : Fin N) : cycleProduct q j N = ∏ i, q i := by
  unfold cycleProduct
  rw [← Fin.prod_univ_eq_prod_range]
  simp only [Nat.cast_add, Nat.cast_one, Fin.cast_val_eq_self]
  have h := Equiv.prod_comp (Equiv.addLeft (j + 1)) q
  change (∏ i, q ((j + 1) + i)) = ∏ i, q i at h
  simpa only [add_assoc, add_comm, add_left_comm] using h

open Fin.NatCast in
private lemma resistance_mul_rate {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (j : Fin N) :
    resistance u w j * u j =
      ∑ k ∈ Finset.range N, cycleProduct (fun i => w i / u i) j k := by
  have hp (k : ℕ) :
      (∏ i ∈ Finset.Icc 1 k, w (j + Fin.ofNat N i) / u (j + Fin.ofNat N i)) =
        cycleProduct (fun i => w i / u i) j k := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp [cycleProduct, Fin.ofNat_eq_cast, Nat.add_comm]
  have hn : N - 1 + 1 = N := Nat.sub_add_cancel (by have := NeZero.ne N; omega)
  unfold resistance
  simp_rw [hp]
  rw [← Finset.Ico_add_one_right_eq_Icc, hn, Finset.sum_Ico_eq_sum_range]
  have hsum := Finset.sum_range_succ' (cycleProduct (fun i => w i / u i) j) (N - 1)
  rw [hn] at hsum
  have hz : cycleProduct (fun i => w i / u i) j 0 = 1 := by simp [cycleProduct]
  rw [hsum, hz]
  simp only [Nat.add_comm 1]
  field_simp [(hu j).ne']
  ring

private lemma resistance_current {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (j : Fin N) :
    resistance u w j * u j - resistance u w (j + 1) * w (j + 1) =
      1 - ∏ i, w i / u i := by
  let q : Fin N → ℝ := fun i => w i / u i
  have hshift : q (j + 1) * (∑ k ∈ Finset.range N, cycleProduct q (j + 1) k) =
      ∑ k ∈ Finset.range N, cycleProduct q j (k + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (cycleProduct_succ q j k).symm
  have hleft := Finset.sum_range_succ (cycleProduct q j) N
  have hright := Finset.sum_range_succ' (cycleProduct q j) N
  have hzero : cycleProduct q j 0 = 1 := by simp [cycleProduct]
  have htotal := cycleProduct_period q j
  have hrate : resistance u w (j + 1) * w (j + 1) =
      q (j + 1) * (resistance u w (j + 1) * u (j + 1)) := by
    dsimp [q]
    field_simp [(hu (j + 1)).ne']
  rw [hrate, resistance_mul_rate u w hu j, resistance_mul_rate u w hu (j + 1)]
  change (∑ k ∈ Finset.range N, cycleProduct q j k) -
    q (j + 1) * (∑ k ∈ Finset.range N, cycleProduct q (j + 1) k) = 1 - ∏ i, q i
  rw [hshift]
  linarith

private lemma resistance_balance {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (j : Fin N) :
    resistance u w (j - 1) * u (j - 1) + resistance u w (j + 1) * w (j + 1) =
      resistance u w j * (u j + w j) := by
  have hprev := resistance_current u w hu (j - 1)
  have hnext := resistance_current u w hu j
  simp only [sub_add_cancel] at hprev
  nlinarith

private lemma stationary_resistance {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (hw : ∀ j, 0 < w j) :
    IsStationary u w (fun j => resistance u w j / (∑ i, resistance u w i)) := by
  have hs := resistance_sum_pos u w hu hw
  refine ⟨fun j => (div_pos (resistance_pos u w hu hw j) hs).le, ?_, ?_⟩
  · rw [← Finset.sum_div, div_self hs.ne']
  · intro j
    have h := resistance_balance u w hu j
    field_simp
    exact h

open Fin.NatCast in
private lemma stationary_eq_resistance {N : ℕ} [NeZero N] (u w p : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (hw : ∀ j, 0 < w j) (hp : IsStationary u w p) :
    ∀ j, p j = resistance u w j / (∑ i, resistance u w i) := by
  classical
  let r := resistance u w
  let f : Fin N → ℝ := fun j => p j / r j
  have hr (j) : 0 < r j := resistance_pos u w hu hw j
  have hpf (j) : p j = f j * r j := by
    dsimp [f]
    exact (div_mul_cancel₀ _ (hr j).ne').symm
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hmax (j) : f j ≤ f m := hm j (Finset.mem_univ j)
  have hstep (j : Fin N) (hj : f j = f m) : f (j + 1) = f m := by
    have hb := hp.2.2 j
    have hbr := resistance_balance u w hu j
    change r (j - 1) * u (j - 1) + r (j + 1) * w (j + 1) =
      r j * (u j + w j) at hbr
    simp_rw [hpf] at hb
    rw [hj] at hb
    have ha := mul_pos (hr (j - 1)) (hu (j - 1))
    have hbpos := mul_pos (hr (j + 1)) (hw (j + 1))
    have hl : 0 ≤ (f m - f (j - 1)) * (r (j - 1) * u (j - 1)) :=
      mul_nonneg (sub_nonneg.mpr (hmax _)) ha.le
    have ht : 0 ≤ (f m - f (j + 1)) * (r (j + 1) * w (j + 1)) :=
      mul_nonneg (sub_nonneg.mpr (hmax _)) hbpos.le
    have he : (f m - f (j - 1)) * (r (j - 1) * u (j - 1)) +
        (f m - f (j + 1)) * (r (j + 1) * w (j + 1)) = 0 := by
      calc
        _ = f m * (r (j - 1) * u (j - 1) + r (j + 1) * w (j + 1)) -
            (f (j - 1) * r (j - 1) * u (j - 1) +
              f (j + 1) * r (j + 1) * w (j + 1)) := by ring
        _ = 0 := by rw [hbr, hb]; ring
    have hz : (f m - f (j + 1)) * (r (j + 1) * w (j + 1)) = 0 := by linarith
    have := (mul_eq_zero.mp hz).resolve_right hbpos.ne'
    linarith
  have hwalk (k : ℕ) : f (m + (k : Fin N)) = f m := by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.cast_add, add_assoc] using hstep (m + (k : Fin N)) ih
  have hconstant (j : Fin N) : f j = f m := by
    simpa only [Fin.cast_val_eq_self, add_sub_cancel] using hwalk (j - m).val
  have hsum : f m * (∑ i, r i) = 1 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i, p i := Finset.sum_congr rfl fun j _ => by simp only [hpf, hconstant]
      _ = 1 := hp.2.1
  have hs : 0 < ∑ i, r i := resistance_sum_pos u w hu hw
  have hf : f m = 1 / (∑ i, r i) := (eq_div_iff hs.ne').mpr hsum
  intro j
  rw [hpf, hconstant, hf]
  dsimp [r]
  ring

private lemma velocity_eq_sum {N : ℕ} [NeZero N] (d : ℝ) (u w p : Fin N → ℝ) :
    motorVelocity d u w p = d / (N : ℝ) * ∑ j, p j * (u j - w j) := by
  have hg (j : Fin N) :
      motorGenerator u w (fun z => d * (z : ℝ) / (N : ℝ)) (j : ℕ) =
        d / (N : ℝ) * (u j - w j) := by
    simp only [motorGenerator]
    have hj : Fin.intCast (j : ℕ) = j := by simp [Fin.intCast, Fin.ofNat_eq_cast]
    rw [hj]
    push_cast
    ring
  unfold motorVelocity
  simp_rw [hg]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma stationary_velocity {N : ℕ} [NeZero N] (d : ℝ) (u w p : Fin N → ℝ)
    (hu : ∀ j, 0 < u j) (hw : ∀ j, 0 < w j) (hp : IsStationary u w p) :
    motorVelocity d u w p = d * (1 - ∏ i, w i / u i) / (∑ i, resistance u w i) := by
  have hsum : (∑ j, resistance u w j * (u j - w j)) =
      (N : ℝ) * (1 - ∏ i, w i / u i) := by
    have hshift := Equiv.sum_comp (Equiv.addRight (1 : Fin N))
      (fun j => resistance u w j * w j)
    change (∑ j, resistance u w (j + 1) * w (j + 1)) =
      ∑ j, resistance u w j * w j at hshift
    have hcurr : (∑ j, (resistance u w j * u j -
        resistance u w (j + 1) * w (j + 1))) = (N : ℝ) * (1 - ∏ i, w i / u i) := by
      simp_rw [resistance_current u w hu]
      simp
      ring
    rw [Finset.sum_sub_distrib, hshift] at hcurr
    simpa only [mul_sub, Finset.sum_sub_distrib] using hcurr
  rw [velocity_eq_sum]
  simp_rw [stationary_eq_resistance u w p hu hw hp]
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, hsum]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

private lemma reverse_cycle_balance {N : ℕ} [NeZero N] (u w : Fin N → ℝ)
    (a : ℝ) (h : (∏ j, u j / w j) = Real.exp a) :
    (∏ j, w j / u j) = Real.exp (-a) := by
  rw [Real.exp_neg, ← h, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [inv_div]

private lemma drift_signs (d Δμ β F R : ℝ) (hd : 0 < d) (hβ : 0 < β) (hR : 0 < R) :
    (0 < d * (1 - Real.exp (-β * (Δμ - F * d))) / R ↔ F < Δμ / d) ∧
    (d * (1 - Real.exp (-β * (Δμ - F * d))) / R = 0 ↔ F = Δμ / d) ∧
    (d * (1 - Real.exp (-β * (Δμ - F * d))) / R < 0 ↔ Δμ / d < F) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hR, zero_mul, mul_pos_iff_of_pos_left hd, sub_pos,
      Real.exp_lt_one_iff, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hβ,
      sub_pos, lt_div_iff₀ hd]
  · constructor
    · intro h
      have hn : d * (1 - Real.exp (-β * (Δμ - F * d))) = 0 := by
        have ht := congrArg (fun x => x * R) h
        simpa [hR.ne'] using ht
      have he : Real.exp (-β * (Δμ - F * d)) = 1 := by
        have := (mul_eq_zero.mp hn).resolve_left hd.ne'
        linarith
      have hz := (Real.exp_eq_one_iff _).mp he
      have hm : Δμ - F * d = 0 := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hβ.ne')
      apply (eq_div_iff hd.ne').mpr
      linarith
    · intro h
      subst F
      simp [div_mul_cancel₀ _ hd.ne']
  · rw [div_lt_iff₀ hR, zero_mul, ← mul_zero d, mul_lt_mul_iff_of_pos_left hd, sub_neg,
      Real.one_lt_exp_iff, neg_mul, neg_pos, ← mul_zero β, mul_lt_mul_iff_of_pos_left hβ,
      sub_neg, div_lt_iff₀ hd]

private lemma singleState_diffusivity (d u w : ℝ) :
    singleStateDiffusivity d u w = (1 / 2) * d ^ 2 * (u + w) := by
  let : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  have hfirst (q : ℝ) : HasDerivAt (singleStateCumulantRate d u w)
      (u * (Real.exp (d * q) * d) + w * (Real.exp (-d * q) * (-d))) q := by
    unfold singleStateCumulantRate
    convert ((((hasDerivAt_id q).const_mul d).exp.sub_const 1).const_mul u).fun_add
      ((((hasDerivAt_id q).const_mul (-d)).exp.sub_const 1).const_mul w) using 1 <;>
      simp
  have hderiv : deriv (singleStateCumulantRate d u w) =
      fun q => u * (Real.exp (d * q) * d) + w * (Real.exp (-d * q) * (-d)) :=
    funext fun q => (hfirst q).deriv
  have hsecond : HasDerivAt
      (fun q => u * (Real.exp (d * q) * d) + w * (Real.exp (-d * q) * (-d)))
      (u * (Real.exp (d * 0) * d * d) + w * (Real.exp (-d * 0) * (-d) * (-d))) 0 := by
    convert (((((hasDerivAt_id 0).const_mul d).exp).mul_const d).const_mul u).fun_add
      (((((hasDerivAt_id 0).const_mul (-d)).exp).mul_const (-d)).const_mul w) using 1 <;>
      simp
  rw [singleStateDiffusivity, hderiv, hsecond.deriv]
  simp only [mul_zero, Real.exp_zero, one_mul]
  ring

private lemma singleState_velocity (d : ℝ) (u w p : Fin 1 → ℝ)
    (hp : IsStationary u w p) : motorVelocity d u w p = d * (u 0 - w 0) := by
  have hp0 : p 0 = 1 := by simpa using hp.2.1
  simp [velocity_eq_sum, hp0]

private lemma singleState_randomness (d u w a : ℝ) (hd : 0 < d)
    (hw : 0 < w) (ha : 0 < a) (hbalance : u / w = Real.exp a) :
    2 * singleStateDiffusivity d u w / (d * (d * (u - w))) =
        Real.cosh (a / 2) / Real.sinh (a / 2) ∧
      1 < 2 * singleStateDiffusivity d u w / (d * (d * (u - w))) := by
  have hu : u = Real.exp a * w := (div_eq_iff hw.ne').mp hbalance
  have he : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have huv : 0 < u - w := by rw [hu]; nlinarith
  have hratio : 2 * singleStateDiffusivity d u w / (d * (d * (u - w))) =
      (u + w) / (u - w) := by
    rw [singleState_diffusivity]
    field_simp
  have hhyper : (u + w) / (u - w) = Real.cosh (a / 2) / Real.sinh (a / 2) := by
    have ht : 0 < Real.exp (a / 2) := Real.exp_pos _
    have hexp : Real.exp a = Real.exp (a / 2) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hsq : 1 < Real.exp (a / 2) ^ 2 := by rw [← hexp]; exact he
    rw [hu, hexp, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp
  refine ⟨hratio.trans hhyper, ?_⟩
  rw [hratio, lt_div_iff₀ huv]
  linarith

private lemma motor_efficiency (d Δμ F v : ℝ) (hd : 0 < d) (hΔμ : 0 < Δμ)
    (hv : 0 < v) (hF : F < Δμ / d) :
    F * v / (Δμ * v / d) = F * d / Δμ ∧ F * d / Δμ < 1 := by
  refine ⟨?_, ?_⟩
  · field_simp
  · rw [div_lt_iff₀ hΔμ, one_mul]
    exact (lt_div_iff₀ hd).mp hF

/-- **Fisher–Kolomeisky–Derrida tightly coupled periodic stepping motor.**
Rates `u F j > 0` and `w F j > 0` on `N ≥ 1` internal states, with cycle length `d > 0`,
chemical free energy `Δμ > 0` and inverse temperature `β = (k_B T)⁻¹ > 0`, obey local
detailed balance `∏ j, u F j / w F j = exp (β * (Δμ - F * d))` at every load `F`. Then a
stationary internal law exists, and every stationary law `p` has `0 < resistance (u F) (w F) j`
for every `j`, `resistancePartition (u F) (w F) = ∑ j, resistance (u F) (w F) j > 0`,
`p j = resistance (u F) (w F) j / resistancePartition (u F) (w F)` for every `j`, and drift
`motorVelocity d (u F) (w F) p = d * (1 - exp (-β * (Δμ - F * d))) / ∑ j, resistance (u F) (w F) j`.
The stall load is `Δμ / d`: the drift is positive exactly below it, zero exactly at it and
negative exactly above it. For one internal state the drift is `d * (u F 0 - w F 0)`,
`singleStateDiffusivity d (u F 0) (w F 0) = (1 / 2) * d ^ 2 * (u F 0 + w F 0)`, the randomness
`2 * singleStateDiffusivity d (u F 0) (w F 0) / (d * motorVelocity d (u F) (w F) p)` is
`coth (β * (Δμ - F * d) / 2) > 1` below stall, and mechanical power divided by chemical power,
`F * v / (Δμ * v / d)` with `v` the drift, is `F * d / Δμ < 1` at positive sub-stall loads.
Here `coth x` is written `Real.cosh x / Real.sinh x`; the partition-function energies
are auxiliary resistance energies, not an equilibrium model for the motor.

Sources: B. Derrida, "Velocity and diffusion constant of a periodic one-dimensional
hopping model", Journal of Statistical Physics 31 (1983), 433–450, Sec. 2,
https://doi.org/10.1007/BF01019492; M. E. Fisher and A. B. Kolomeisky, "The force
exerted by a molecular motor", PNAS 96 (1999), 6597–6602, Eqs. (1)–(9), (16)–(19),
(A1)–(A2), https://doi.org/10.1073/pnas.96.12.6597. The sources do not prove the
partition-function form `resistancePartition` of the normalizer. -/
public theorem tightly_coupled_periodic_motor (N : ℕ) [NeZero N]
    (d Δμ β : ℝ) (hd : 0 < d) (hΔμ : 0 < Δμ) (hβ : 0 < β)
    (u w : ℝ → Fin N → ℝ)
    (hu : ∀ F j, 0 < u F j) (hw : ∀ F j, 0 < w F j)
    (hbalance : ∀ F, (∏ j, u F j / w F j) = Real.exp (β * (Δμ - F * d))) :
    (∀ F, ∃ p : Fin N → ℝ, IsStationary (u F) (w F) p) ∧
    (∀ F (p : Fin N → ℝ), IsStationary (u F) (w F) p →
      (∀ j, 0 < resistance (u F) (w F) j) ∧
      resistancePartition (u F) (w F) = ∑ j, resistance (u F) (w F) j ∧
      (∀ j, p j = resistance (u F) (w F) j / resistancePartition (u F) (w F)) ∧
      0 < ∑ j, resistance (u F) (w F) j ∧
      motorVelocity d (u F) (w F) p =
        d * (1 - Real.exp (-β * (Δμ - F * d))) / (∑ j, resistance (u F) (w F) j) ∧
      (0 < motorVelocity d (u F) (w F) p ↔ F < Δμ / d) ∧
      (motorVelocity d (u F) (w F) p = 0 ↔ F = Δμ / d) ∧
      (motorVelocity d (u F) (w F) p < 0 ↔ Δμ / d < F)) ∧
    (∀ p : Fin N → ℝ, IsStationary (u (Δμ / d)) (w (Δμ / d)) p →
      motorVelocity d (u (Δμ / d)) (w (Δμ / d)) p = 0) ∧
    (N = 1 → ∀ F (p : Fin N → ℝ), IsStationary (u F) (w F) p →
      motorVelocity d (u F) (w F) p = d * (u F 0 - w F 0) ∧
      singleStateDiffusivity d (u F 0) (w F 0) = (1 / 2) * d ^ 2 * (u F 0 + w F 0) ∧
      (F < Δμ / d →
        2 * singleStateDiffusivity d (u F 0) (w F 0) / (d * motorVelocity d (u F) (w F) p) =
          Real.cosh (β * (Δμ - F * d) / 2) / Real.sinh (β * (Δμ - F * d) / 2) ∧
        1 < 2 * singleStateDiffusivity d (u F 0) (w F 0) /
          (d * motorVelocity d (u F) (w F) p)) ∧
      (0 < F → F < Δμ / d →
        F * motorVelocity d (u F) (w F) p / (Δμ * motorVelocity d (u F) (w F) p / d) =
          F * d / Δμ ∧ F * d / Δμ < 1))
    := by
  have hmain (F : ℝ) (p : Fin N → ℝ) (hp : IsStationary (u F) (w F) p) :
      (∀ j, 0 < resistance (u F) (w F) j) ∧
      resistancePartition (u F) (w F) = ∑ j, resistance (u F) (w F) j ∧
      (∀ j, p j = resistance (u F) (w F) j / resistancePartition (u F) (w F)) ∧
      0 < ∑ j, resistance (u F) (w F) j ∧
      motorVelocity d (u F) (w F) p =
        d * (1 - Real.exp (-β * (Δμ - F * d))) / (∑ j, resistance (u F) (w F) j) ∧
      (0 < motorVelocity d (u F) (w F) p ↔ F < Δμ / d) ∧
      (motorVelocity d (u F) (w F) p = 0 ↔ F = Δμ / d) ∧
      (motorVelocity d (u F) (w F) p < 0 ↔ Δμ / d < F) := by
    have hr := resistance_pos (u F) (w F) (hu F) (hw F)
    have hR := resistance_sum_pos (u F) (w F) (hu F) (hw F)
    have hZ := resistance_partition_eq (u F) (w F) (hu F) (hw F)
    have hb := reverse_cycle_balance (u F) (w F) (β * (Δμ - F * d)) (hbalance F)
    have hv : motorVelocity d (u F) (w F) p =
        d * (1 - Real.exp (-β * (Δμ - F * d))) / (∑ j, resistance (u F) (w F) j) := by
      simpa only [hb, neg_mul] using stationary_velocity d (u F) (w F) p (hu F) (hw F) hp
    obtain ⟨hpos, hzero, hneg⟩ := drift_signs d Δμ β F (∑ j, resistance (u F) (w F) j)
      hd hβ hR
    refine ⟨hr, hZ, ?_, hR, hv, ?_, ?_, ?_⟩
    · intro j
      rw [hZ]
      exact stationary_eq_resistance (u F) (w F) p (hu F) (hw F) hp j
    · rwa [hv]
    · rwa [hv]
    · rwa [hv]
  refine ⟨?_, hmain, ?_, ?_⟩
  · intro F
    exact ⟨_, stationary_resistance (u F) (w F) (hu F) (hw F)⟩
  · intro p hp
    obtain ⟨_, _, _, _, _, _, hzero, _⟩ := hmain (Δμ / d) p hp
    exact hzero.mpr rfl
  · intro hN
    subst N
    intro F p hp
    have hv := singleState_velocity d (u F) (w F) p hp
    have hb : u F 0 / w F 0 = Real.exp (β * (Δμ - F * d)) := by simpa using hbalance F
    obtain ⟨_, _, _, _, _, hpos, _, _⟩ := hmain F p hp
    refine ⟨hv, singleState_diffusivity d (u F 0) (w F 0), ?_, ?_⟩
    · intro hF
      have ha : 0 < β * (Δμ - F * d) :=
        mul_pos hβ (sub_pos.mpr ((lt_div_iff₀ hd).mp hF))
      rw [hv]
      exact singleState_randomness d (u F 0) (w F 0) (β * (Δμ - F * d)) hd (hw F 0) ha hb
    · intro _ hF
      exact motor_efficiency d Δμ F (motorVelocity d (u F) (w F) p) hd hΔμ (hpos.mpr hF) hF

end WantedExt.Biology.TightlyCoupledPeriodicMotorWanted
