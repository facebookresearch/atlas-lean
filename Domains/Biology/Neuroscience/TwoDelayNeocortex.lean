/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Two cortical populations with delayed inhibition and excitation

In dimensionless time, both populations have unit leak. Each receives its own delayed
inhibitory input and the other population's delayed excitatory input, with the same law `S`
for both. For positive delays, strengths and input scales and strictly increasing `S`, the
constant equilibria are exactly the diagonal pairs satisfying one scalar balance equation.
At the diagonal constant history `(s,s)`, the history derivative needs differentiability of
`S` only at `b₁*s` and `b₂*s`. Positive cross-gain separates the two exponential-mode factors.
With nonnegative self-gain and positive cross-gain, a nonzero constant mode (exponent zero)
exists exactly when the cross-gain is one plus the self-gain, and every such mode is symmetric.
These linear statements do not establish nonlinear periodic solutions.

Source: S. Visser et al., *Analysis of stability and bifurcations of fixed points and periodic
solutions of a lumped model of neocortex with two delays* (2012), §1, equations (3)–(4);
§2.1, equations (5)–(11); §2.2, equations (14a,b).
<https://doi.org/10.1186/2190-8567-2-8>
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.TwoDelayNeocortex

/-- The two positive delays in dimensionless time, for self-inhibition and cross-excitation. -/
structure Delays where
  /-- Lag of self-inhibition. -/
  selfLag : ℝ
  /-- Lag of cross-excitation. -/
  crossLag : ℝ
  /-- Self-inhibition is delayed. -/
  self_pos : 0 < selfLag
  /-- Cross-excitation is delayed. -/
  cross_pos : 0 < crossLag

/-- Times of a history with two positive delays, measured relative to its present. -/
abbrev Window (d : Delays) := Set.Icc (-max d.selfLag d.crossLag) (0 : ℝ)

/-- The present endpoint of the history window for two positive delays. -/
def Delays.now (d : Delays) : Window d :=
  ⟨0, by exact ⟨neg_nonpos.mpr (d.self_pos.le.trans (le_max_left ..)), le_rfl⟩⟩

/-- The time at which the history supplies self-feedback, for two positive delays. -/
def Delays.selfTime (d : Delays) : Window d :=
  ⟨-d.selfLag, neg_le_neg (le_max_left ..), neg_nonpos.mpr d.self_pos.le⟩

/-- The time at which the history supplies cross-feedback, for two positive delays. -/
def Delays.crossTime (d : Delays) : Window d :=
  ⟨-d.crossLag, neg_le_neg (le_max_right ..), neg_nonpos.mpr d.cross_pos.le⟩

/-- The dimensionless field on continuous histories for two positive delays. The coefficients
are real inputs; positive strengths `a₁,a₂` and scales `b₁,b₂` give the model's sign convention
for an increasing firing law `S`. -/
noncomputable def field (d : Delays) (S : ℝ → ℝ) (a₁ a₂ b₁ b₂ : ℝ)
    (h : C(Window d, ℝ × ℝ)) : ℝ × ℝ :=
  (- (h d.now).1 - a₁ * S (b₁ * (h d.selfTime).1) + a₂ * S (b₂ * (h d.crossTime).2),
   - (h d.now).2 - a₁ * S (b₁ * (h d.selfTime).2) + a₂ * S (b₂ * (h d.crossTime).1))

/-- For positive delays, positive strengths and input scales, and a strictly increasing firing
law, a constant pair is an equilibrium exactly when its coordinates agree and its first
coordinate satisfies the scalar balance equation. No inverse firing law is required. -/
theorem equilibrium_iff (d : Delays) {S : ℝ → ℝ} (hS : StrictMono S)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (p q : ℝ) : field d S a₁ a₂ b₁ b₂ (.const _ (p, q)) = 0 ↔
      p = q ∧ -p - a₁ * S (b₁ * p) + a₂ * S (b₂ * p) = 0 := by
  change (_, _) = ((0 : ℝ), (0 : ℝ)) ↔ _
  rw [Prod.mk.injEq]
  change (-p - a₁ * S (b₁ * p) + a₂ * S (b₂ * q) = 0 ∧
    -q - a₁ * S (b₁ * q) + a₂ * S (b₂ * p) = 0) ↔ _
  have hm : StrictMono fun x : ℝ => x + a₁ * S (b₁ * x) + a₂ * S (b₂ * x) := by
    intro x y hxy
    exact add_lt_add (add_lt_add hxy (mul_lt_mul_of_pos_left
      (hS (mul_lt_mul_of_pos_left hxy hb₁)) ha₁))
      (mul_lt_mul_of_pos_left (hS (mul_lt_mul_of_pos_left hxy hb₂)) ha₂)
  constructor
  · rintro ⟨h₁, h₂⟩
    have hpq : p = q := hm.injective (by linarith)
    exact ⟨hpq, hpq ▸ h₁⟩
  · rintro ⟨rfl, h⟩
    exact ⟨h, h⟩

/-- For positive delays and a firing law vanishing at zero, the zero constant history is an
 equilibrium for all real feedback strengths and input scales. -/
theorem origin_equilibrium (d : Delays) {S : ℝ → ℝ} (hS : S 0 = 0) (a₁ a₂ b₁ b₂ : ℝ) :
    field d S a₁ a₂ b₁ b₂ (.const _ (0, 0)) = 0 := by
  simp [field, hS]

/-- The linear delayed field evaluated on present, self-lagged and cross-lagged pairs, with
unit leak and coefficients `k₁,k₂`. Using the same expression over `ℝ` and `ℂ` extends the
real first variation by complex linearity. -/
def linearField {K : Type*} [CommRing K] (k₁ k₂ : K) (now self cross : K × K) : K × K :=
  (-now.1 - k₁ * self.1 + k₂ * cross.2, -now.2 - k₁ * self.2 + k₂ * cross.1)

/-- For a real firing law with derivatives `s₁,s₂` at `b₁*s,b₂*s`, the field with positive
delays is Fréchet differentiable at the constant history `(s,s)`. On every continuous
perturbation the derivative uses the two separate lag evaluations, with gains
`a₁*b₁*s₁` and `a₂*b₂*s₂`. This identity needs neither equilibrium nor positive slopes. -/
theorem firstVariation (d : Delays) {S : ℝ → ℝ} (a₁ a₂ b₁ b₂ s s₁ s₂ : ℝ)
    (h₁ : HasDerivAt S s₁ (b₁ * s)) (h₂ : HasDerivAt S s₂ (b₂ * s)) :
    DifferentiableAt ℝ (field d S a₁ a₂ b₁ b₂) (.const _ (s, s)) ∧
      ∀ u, fderiv ℝ (field d S a₁ a₂ b₁ b₂) (.const _ (s, s)) u =
        linearField (a₁ * b₁ * s₁) (a₂ * b₂ * s₂) (u d.now) (u d.selfTime) (u d.crossTime) := by
  let ev (t : Window d) := ContinuousMap.evalCLM (M := ℝ × ℝ) ℝ t
  let x (t : Window d) := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ev t)
  let y (t : Window d) := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ev t)
  let c : C(Window d, ℝ × ℝ) := .const _ (s, s)
  have hx := (((x d.now).hasFDerivAt (x := c)).neg.sub
    ((h₁.comp_hasFDerivAt c (((x d.selfTime).hasFDerivAt).const_mul b₁)).const_mul a₁)).add
      ((h₂.comp_hasFDerivAt c (((y d.crossTime).hasFDerivAt).const_mul b₂)).const_mul a₂)
  have hy := (((y d.now).hasFDerivAt (x := c)).neg.sub
    ((h₁.comp_hasFDerivAt c (((y d.selfTime).hasFDerivAt).const_mul b₁)).const_mul a₁)).add
      ((h₂.comp_hasFDerivAt c (((x d.crossTime).hasFDerivAt).const_mul b₂)).const_mul a₂)
  have h : HasFDerivAt (field d S a₁ a₂ b₁ b₂) _ c := hx.prodMk hy
  refine ⟨h.differentiableAt, fun u => ?_⟩
  rw [h.fderiv]
  apply Prod.ext
  · change -(u d.now).1 - a₁ * (s₁ * (b₁ * (u d.selfTime).1)) +
        a₂ * (s₂ * (b₂ * (u d.crossTime).2)) = _
    dsimp [linearField]
    ring
  · change -(u d.now).2 - a₁ * (s₁ * (b₁ * (u d.selfTime).2)) +
        a₂ * (s₂ * (b₂ * (u d.crossTime).1)) = _
    dsimp [linearField]
    ring

/-- A sampled gain is positive if its strength, input scale and the firing law's derivative
at that sampled input are all positive. Strict monotonicity alone is not a slope hypothesis. -/
theorem gain_pos {S : ℝ → ℝ} {a b s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 < deriv S (b * s)) : 0 < a * b * deriv S (b * s) := mul_pos (mul_pos ha hb) hs

/-- For arbitrary real gains and three real sample pairs, applying the complex linear field to
their real embeddings gives the embedding of the real first-variation expression. -/
theorem linearField_ofReal (k₁ k₂ : ℝ) (n i e : ℝ × ℝ) :
    linearField (k₁ : ℂ) (k₂ : ℂ) (n.map Complex.ofReal Complex.ofReal)
      (i.map Complex.ofReal Complex.ofReal) (e.map Complex.ofReal Complex.ofReal) =
      (linearField k₁ k₂ n i e).map Complex.ofReal Complex.ofReal := by
  simp [linearField, Prod.map]

/-- The complex linearized delay equation in real time, for two positive delays and arbitrary
real gains. The derivative equals the field on actual translated values of the trajectory. -/
def SolvesLinear (d : Delays) (k₁ k₂ : ℝ) (u : ℝ → ℂ × ℂ) : Prop :=
  ∀ t, HasDerivAt u (linearField (k₁ : ℂ) (k₂ : ℂ) (u t)
    (u (t - d.selfLag)) (u (t - d.crossLag))) t

/-- A complex exponential trajectory with growth exponent `z`, amplitudes `v`, and real time. -/
noncomputable def mode (z : ℂ) (v : ℂ × ℂ) (t : ℝ) : ℂ × ℂ :=
  (Complex.exp (z * t) * v.1, Complex.exp (z * t) * v.2)

private theorem mode_deriv (z : ℂ) (v : ℂ × ℂ) (t : ℝ) :
    HasDerivAt (mode z v) (Complex.exp (z * t) * z * v.1,
      Complex.exp (z * t) * z * v.2) t := by
  have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have he := (hr.const_mul z).cexp
  unfold mode
  simpa only [mul_one] using (he.mul_const v.1).prodMk (he.mul_const v.2)

/-- Diagonal entry of the exponential residual for positive delays, real self-gain and complex
exponent `z`: unit leak plus the lagged self-interaction and the derivative term. -/
noncomputable def diagonal (d : Delays) (k₁ : ℝ) (z : ℂ) : ℂ :=
  z + 1 + k₁ * Complex.exp (-z * d.selfLag)

/-- Cross-gain times the exponential shift at the cross-delay; the characteristic matrix has
its negative off diagonal. The delays are positive and the gain is real. -/
noncomputable def crossTerm (d : Delays) (k₂ : ℝ) (z : ℂ) : ℂ :=
  k₂ * Complex.exp (-z * d.crossLag)

/-- The two-population characteristic matrix with positive delays, real gains and exponent `z`.
Its kernel condition is derived from the real-time delay equation in `mode_iff_matrix`. -/
noncomputable def characteristic (d : Delays) (k₁ k₂ : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![diagonal d k₁ z, -crossTerm d k₂ z; -crossTerm d k₂ z, diagonal d k₁ z]

private theorem exp_shift (z : ℂ) (t τ : ℝ) :
    Complex.exp (z * ((t - τ : ℝ) : ℂ)) = Complex.exp (z * t) * Complex.exp (-z * τ) := by
  rw [Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add, neg_mul]

private theorem matrix_zero_iff (d : Delays) (k₁ k₂ : ℝ) (z : ℂ) (v : ℂ × ℂ) :
    (characteristic d k₁ k₂ z).mulVec ![v.1, v.2] = 0 ↔
      diagonal d k₁ z * v.1 - crossTerm d k₂ z * v.2 = 0 ∧
      diagonal d k₁ z * v.2 - crossTerm d k₂ z * v.1 = 0 := by
  rw [funext_iff, Fin.forall_fin_two]
  simp [characteristic, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg, add_comm]

private theorem residual (d : Delays) (k₁ k₂ : ℝ) (z : ℂ) (v : ℂ × ℂ) (t : ℝ) :
    (Complex.exp (z * t) * z * v.1, Complex.exp (z * t) * z * v.2) -
        linearField (k₁ : ℂ) (k₂ : ℂ) (mode z v t) (mode z v (t - d.selfLag))
          (mode z v (t - d.crossLag)) =
      (Complex.exp (z * t) * (diagonal d k₁ z * v.1 - crossTerm d k₂ z * v.2),
       Complex.exp (z * t) * (diagonal d k₁ z * v.2 - crossTerm d k₂ z * v.1)) := by
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, linearField, mode, exp_shift,
    diagonal, crossTerm] <;> ring

/-- For two positive delays, arbitrary real gains, a complex exponent and amplitude pair, the
exponential trajectory solves the linearized delay equation in real time exactly when the
characteristic matrix annihilates that pair. This includes the zero amplitude. -/
theorem mode_iff_matrix (d : Delays) (k₁ k₂ : ℝ) (z : ℂ) (v : ℂ × ℂ) :
    SolvesLinear d k₁ k₂ (mode z v) ↔ (characteristic d k₁ k₂ z).mulVec ![v.1, v.2] = 0 := by
  rw [matrix_zero_iff]
  constructor
  · intro h
    have hr := residual d k₁ k₂ z v 0
    rw [(mode_deriv z v 0).unique (h 0), sub_self] at hr
    simpa using (Prod.mk.inj hr.symm)
  · rintro ⟨h₁, h₂⟩ t
    have hr := residual d k₁ k₂ z v t
    rw [h₁, h₂, mul_zero] at hr
    exact (sub_eq_zero.mp hr) ▸ mode_deriv z v t

/-- For positive delays and arbitrary real gains, the determinant at a complex exponent is the
product of the antisymmetric (plus) and symmetric (minus) factors. -/
theorem det_characteristic (d : Delays) (k₁ k₂ : ℝ) (z : ℂ) :
    (characteristic d k₁ k₂ z).det =
      (diagonal d k₁ z + crossTerm d k₂ z) * (diagonal d k₁ z - crossTerm d k₂ z) := by
  rw [Matrix.det_fin_two]
  change _ * _ - (-_) * (-_) = _
  dsimp [characteristic]
  ring

/-- With positive delays and positive cross-gain (and arbitrary real self-gain), the symmetric
and antisymmetric factors are different at every complex exponent; in particular their roots
cannot coincide. -/
theorem factors_ne (d : Delays) (k₁ : ℝ) {k₂ : ℝ} (hk₂ : 0 < k₂) (z : ℂ) :
    diagonal d k₁ z - crossTerm d k₂ z ≠ diagonal d k₁ z + crossTerm d k₂ z := by
  have hb : crossTerm d k₂ z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hk₂.ne')
    (Complex.exp_ne_zero _)
  intro he
  apply hb
  linear_combination -(1 / 2 : ℂ) * he

/-- For positive delays, real self-gain and positive cross-gain, a nonzero exponential
amplitude solves the linear delay equation exactly in one of two cases: its coordinates
agree and the minus factor vanishes, or they are negatives and the plus factor vanishes. -/
theorem mode_iff_factors (d : Delays) (k₁ : ℝ) {k₂ : ℝ} (hk₂ : 0 < k₂) (z : ℂ)
    (v : ℂ × ℂ) (hv : v ≠ 0) : SolvesLinear d k₁ k₂ (mode z v) ↔
      (diagonal d k₁ z - crossTerm d k₂ z = 0 ∧ v.1 = v.2) ∨
      (diagonal d k₁ z + crossTerm d k₂ z = 0 ∧ v.1 = -v.2) := by
  rw [mode_iff_matrix, matrix_zero_iff]
  constructor
  · rintro ⟨hx, hy⟩
    have hs : (diagonal d k₁ z - crossTerm d k₂ z) * (v.1 + v.2) = 0 := by
      linear_combination hx + hy
    have ha : (diagonal d k₁ z + crossTerm d k₂ z) * (v.1 - v.2) = 0 := by
      linear_combination hx - hy
    by_cases hm : diagonal d k₁ z - crossTerm d k₂ z = 0
    · have hp : diagonal d k₁ z + crossTerm d k₂ z ≠ 0 := fun h =>
        factors_ne d k₁ hk₂ z (hm.trans h.symm)
      exact Or.inl ⟨hm, sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left hp)⟩
    · have hsum := (mul_eq_zero.mp hs).resolve_left hm
      have hdiff : v.1 - v.2 ≠ 0 := by
        intro h
        apply hv
        apply Prod.ext
        · change v.1 = 0
          linear_combination (1 / 2 : ℂ) * hsum + (1 / 2 : ℂ) * h
        · change v.2 = 0
          linear_combination (1 / 2 : ℂ) * hsum - (1 / 2 : ℂ) * h
      exact Or.inr ⟨(mul_eq_zero.mp ha).resolve_right hdiff, eq_neg_of_add_eq_zero_left hsum⟩
  · rintro (⟨hm, he⟩ | ⟨hp, he⟩)
    · rw [he, sub_eq_zero.mp hm]
      exact ⟨sub_self _, sub_self _⟩
    · rw [he, eq_neg_of_add_eq_zero_left hp]
      constructor <;> ring

/-- For positive delays, arbitrary real self-gain and positive cross-gain, a complex exponent
supports a nonzero exponential solution if and only if the characteristic determinant vanishes.
The amplitudes `(1,1)` and `(1,-1)` witness the two possible factors. -/
theorem exists_mode_iff_det (d : Delays) (k₁ : ℝ) {k₂ : ℝ} (hk₂ : 0 < k₂) (z : ℂ) :
    (∃ v : ℂ × ℂ, v ≠ 0 ∧ SolvesLinear d k₁ k₂ (mode z v)) ↔
      (characteristic d k₁ k₂ z).det = 0 := by
  rw [det_characteristic, mul_eq_zero]
  constructor
  · rintro ⟨v, hv, h⟩
    rcases (mode_iff_factors d k₁ hk₂ z v hv).mp h with ⟨hm, _⟩ | ⟨hp, _⟩
    · exact Or.inr hm
    · exact Or.inl hp
  · rintro (hp | hm)
    · have hv : ((1, -1) : ℂ × ℂ) ≠ 0 := by simp
      exact ⟨_, hv, (mode_iff_factors d k₁ hk₂ z _ hv).mpr (.inr ⟨hp, by simp⟩)⟩
    · have hv : ((1, 1) : ℂ × ℂ) ≠ 0 := by simp
      exact ⟨_, hv, (mode_iff_factors d k₁ hk₂ z _ hv).mpr (.inl ⟨hm, rfl⟩)⟩

/-- With positive delays, nonnegative self-gain and positive cross-gain, a given nonzero
amplitude is a zero-exponent solution if and only if the cross-gain equals one plus the
self-gain and the amplitude is symmetric. This is not a nonlinear bifurcation criterion. -/
theorem zero_mode_iff (d : Delays) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 < k₂)
    (v : ℂ × ℂ) (hv : v ≠ 0) : SolvesLinear d k₁ k₂ (mode 0 v) ↔
      k₂ = 1 + k₁ ∧ v.1 = v.2 := by
  rw [mode_iff_factors d k₁ hk₂ 0 v hv]
  have hp : (1 : ℂ) + k₁ + k₂ ≠ 0 := by exact_mod_cast (show (1 : ℝ) + k₁ + k₂ ≠ 0 by linarith)
  have hm : (1 : ℂ) + k₁ - k₂ = 0 ↔ k₂ = 1 + k₁ := by
    rw [sub_eq_zero, eq_comm]
    exact_mod_cast Iff.rfl
  simp [diagonal, crossTerm, hp, hm]

/-- Exchanging the two components of every sample exchanges the two outputs of the field.
Both populations use the same law, strengths, input scales and positive delays; no monotonicity
or slope hypothesis is needed for this symmetry. -/
theorem field_swap (d : Delays) (S : ℝ → ℝ) (a₁ a₂ b₁ b₂ : ℝ) (u : C(Window d, ℝ × ℝ)) :
    field d S a₁ a₂ b₁ b₂ (⟨fun t => (u t).swap, continuous_swap.comp u.continuous⟩) =
      (field d S a₁ a₂ b₁ b₂ u).swap := rfl

/-- For positive delays, a nonnegative self-gain and a positive cross-gain, a nonzero constant
exponential mode exists exactly at cross-gain one plus self-gain. -/
theorem exists_zero_mode_iff (d : Delays) {k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 < k₂) :
    (∃ v : ℂ × ℂ, v ≠ 0 ∧ SolvesLinear d k₁ k₂ (mode 0 v)) ↔ k₂ = 1 + k₁ := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact ((zero_mode_iff d hk₁ hk₂ v hv).mp h).1
  · intro h
    have hv : ((1, 1) : ℂ × ℂ) ≠ 0 := by simp
    exact ⟨_, hv, (zero_mode_iff d hk₁ hk₂ _ hv).mpr ⟨h, rfl⟩⟩

end Domains.Biology.Neuroscience.TwoDelayNeocortex
