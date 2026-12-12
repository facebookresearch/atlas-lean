/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import MathlibExt.LinearAlgebra.Matrix.SpecialUnitaryFinTwo
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler rotations of a single qubit

We use the signs of Barenco et al., *Elementary gates for quantum computation*,
Phys. Rev. A **52** (1995), §4, Lemmas 4.1–4.2. In particular the upper-right entry of the
$y$-rotation is the **positive** sine of the half-angle.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.QuantumInformation.SingleQubitEuler

open Matrix
open scoped Matrix ComplexConjugate

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- Rotation about the $y$ axis in Barenco's convention: the matrix
$\begin{pmatrix} \cos(θ/2) & \sin(θ/2) \\ -\sin(θ/2) & \cos(θ/2) \end{pmatrix}$. -/
def rotationY (θ : ℝ) : Mat₂ :=
  !![(Real.cos (θ / 2) : ℂ), Real.sin (θ / 2); -(Real.sin (θ / 2) : ℂ), Real.cos (θ / 2)]

/-- Rotation about the $z$ axis, with diagonal entries $e^{iα/2}$ and $e^{-iα/2}$. -/
def rotationZ (α : ℝ) : Mat₂ :=
  !![(Circle.exp (α / 2) : ℂ), 0; 0, (Circle.exp (-(α / 2)) : ℂ)]

/-- The scalar phase $e^{iδ} I$, not a relative phase between the basis states. -/
def phase (δ : ℝ) : Mat₂ := (Circle.exp δ : ℂ) • 1

/-- The Pauli $X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, which exchanges the two
basis states. -/
def bitFlip : Mat₂ := !![0, 1; 1, 0]

private lemma rotationY_mul (t u : ℝ) : rotationY t * rotationY u = rotationY (t + u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationY, Matrix.mul_apply, Fin.sum_univ_two, add_div, Real.cos_add, Real.sin_add] <;>
    ring

private lemma rotationZ_mul (a b : ℝ) : rotationZ a * rotationZ b = rotationZ (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationZ, Matrix.mul_apply, Fin.sum_univ_two, add_div, neg_add_rev, Circle.exp_add,
      ← Complex.exp_add, mul_comm]

private lemma bitFlip_conjugates (t : ℝ) :
    bitFlip * rotationY t * bitFlip = rotationY (-t) ∧
      bitFlip * rotationZ t * bitFlip = rotationZ (-t) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [bitFlip, rotationY, rotationZ, Matrix.mul_apply, Fin.sum_univ_two, neg_div]

private lemma sandwich_entry (u v x : ℝ) :
    (Circle.exp u : ℂ) * (x : ℂ) * (Circle.exp v : ℂ) = x * (Circle.exp (u + v) : ℂ) := by
  rw [Circle.exp_add, Circle.coe_mul]
  ring

private lemma polar_entries (u v t : ℝ) :
    let a := (Real.cos t : ℂ) * (Circle.exp u : ℂ)
    let b := (Real.sin t : ℂ) * (Circle.exp v : ℂ)
    !![a, b; -conj b, conj a] = rotationZ (u + v) * rotationY (2 * t) * rotationZ (u - v) := by
  have hconj (x : ℝ) : conj (Circle.exp x : ℂ) = (Circle.exp (-x) : ℂ) := by
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationY, rotationZ, Matrix.mul_apply, Fin.sum_univ_two, -Circle.coe_exp,
      -Circle.exp_add, -Circle.exp_sub, -Circle.exp_neg, -Complex.ofReal_cos, -Complex.ofReal_sin,
      hconj, sandwich_entry, mul_neg, neg_mul, show 2 * t / 2 = t by ring,
      show (u + v) / 2 + (u - v) / 2 = u by ring,
      show (u + v) / 2 + -((u - v) / 2) = v by ring,
      show -((u + v) / 2) + (u - v) / 2 = -v by ring,
      show -((u + v) / 2) + -((u - v) / 2) = -u by ring]

private lemma special_euler (W : Mat₂) (hW : W ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α θ β : ℝ, W = rotationZ α * rotationY θ * rotationZ β := by
  obtain ⟨a, b, rfl, hab⟩ := exists_eq_of_mem_specialUnitaryGroup_fin_two W hW
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hab
  let t := Real.arccos ‖a‖
  have hc : Real.cos t = ‖a‖ :=
    Real.cos_arccos (by linarith [norm_nonneg a]) (by nlinarith [sq_nonneg ‖b‖])
  have hs : Real.sin t = ‖b‖ := by
    rw [Real.sin_arccos, show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg b)]
  refine ⟨a.arg + b.arg, 2 * t, a.arg - b.arg, ?_⟩
  simpa only [hc, hs, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] using
    polar_entries a.arg b.arg t

private lemma phase_mul (δ ε : ℝ) : phase δ * phase ε = phase (δ + ε) := by
  simp [phase, Circle.exp_add, smul_smul, mul_comm]

private lemma phase_mem (δ : ℝ) : phase δ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, phase, star_smul, star_one]
  have h : (Circle.exp δ : ℂ) * star (Circle.exp δ : ℂ) = 1 := by
    change (Circle.exp δ : ℂ) * conj (Circle.exp δ : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, h, one_smul]

private lemma remove_phase (U : Mat₂) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ δ : ℝ, phase (-δ) * U ∈ specialUnitaryGroup (Fin 2) ℂ := by
  have h := congrArg norm (det_of_mem_unitary hU).2
  have hsq : ‖U.det‖ * ‖U.det‖ = 1 := by simpa using h
  obtain ⟨p, hp⟩ := (Complex.norm_eq_one_iff U.det).mp (by nlinarith [norm_nonneg U.det, hsq])
  refine ⟨p / 2, mem_specialUnitaryGroup_iff.mpr ⟨(unitaryGroup _ _).mul_mem (phase_mem _) hU, ?_⟩⟩
  have hd (x : ℝ) : (phase x).det = (Circle.exp (x + x) : ℂ) := by
    simp [phase, Circle.exp_add, pow_two]
  rw [det_mul, hd, ← hp, ← Circle.coe_exp, ← Circle.coe_mul, ← Circle.exp_add,
    show -(p / 2) + -(p / 2) + p = 0 by ring, Circle.exp_zero, Circle.coe_one]

private lemma unitary_euler (U : Mat₂) (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    ∃ δ α θ β : ℝ, U = phase δ * rotationZ α * rotationY θ * rotationZ β := by
  obtain ⟨δ, hδ⟩ := remove_phase U hU
  obtain ⟨α, θ, β, hW⟩ := special_euler _ hδ
  refine ⟨δ, α, θ, β, ?_⟩
  calc
    U = phase δ * (phase (-δ) * U) := by
      rw [← mul_assoc, phase_mul, add_neg_cancel, phase]
      simp
    _ = _ := by rw [hW]; simp only [mul_assoc]

/-- **Single-qubit Euler decomposition** (Barenco et al., Lemmas 4.1–4.2).
Every two-dimensional unitary is exactly a scalar phase times a $z$-$y$-$z$ rotation product.
For determinant one, the scalar phase can be omitted. On either axis the angles add under
multiplication, and conjugating by Pauli $X$ negates the angle. -/
theorem euler_decomposition :
    (∀ U : Mat₂, U ∈ unitaryGroup (Fin 2) ℂ →
      ∃ δ α θ β : ℝ, U = phase δ * rotationZ α * rotationY θ * rotationZ β) ∧
    (∀ W : Mat₂, W ∈ specialUnitaryGroup (Fin 2) ℂ →
      ∃ α θ β : ℝ, W = rotationZ α * rotationY θ * rotationZ β) ∧
    (∀ t u : ℝ, rotationY t * rotationY u = rotationY (t + u)) ∧
    (∀ a b : ℝ, rotationZ a * rotationZ b = rotationZ (a + b)) ∧
    (∀ t : ℝ, bitFlip * rotationY t * bitFlip = rotationY (-t)) ∧
    (∀ a : ℝ, bitFlip * rotationZ a * bitFlip = rotationZ (-a)) :=
  ⟨unitary_euler, special_euler, rotationY_mul, rotationZ_mul,
    fun t => (bitFlip_conjugates t).1, fun a => (bitFlip_conjugates a).2⟩

end MathlibExt.QuantumInformation.SingleQubitEuler
