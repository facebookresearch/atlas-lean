/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Wild-type and mutant dynamics under mutagenesis

This module defines the mutagenesis operator and its trajectory for wild-type and mutant virus
abundances under mutagenesis, and proves their closed-form dynamics: the coordinates satisfy
the coupled wild-type and mutant equations, their sum satisfies the closed total-virus
equation, and at every nonnegative time the total, wild-type and mutant populations are the
stated exponentials.

Source: G. Lobinska, Y. Pilpel, M. A. Nowak, "Evolutionary safety of lethal mutagenesis driven
by antiviral treatment", PLoS Biology 21 (2023), e3002214, equations (23A)–(23C) and
(25A)–(25C), https://doi.org/10.1371/journal.pbio.3002214.
-/

@[expose] public section

namespace WantedExt.Biology.WildTypeMutantDynamicsWanted

/-- **Mutagenesis operator.** Constant replication and clearance dynamics without back mutation,
with fidelity `q = 1 - u`: the linear map
`(x, y) ↦ (x (b q^{m+n} - a), x b q^m (1 - q^n) + y (b q^m - a))`, with matrix
`[[b q^{m+n} - a, 0], [b q^m (1 - q^n), b q^m - a]]`. The coordinates are wild-type and mutant
abundances, respectively. -/
def mutagenesisOperator (a b u : ℝ) (m n : ℕ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  let q := 1 - u
  ((b * q ^ (m + n) - a) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((b * q ^ m * (1 - q ^ n)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (b * q ^ m - a) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- **Mutagenesis trajectory.** The unique global solution `z : ℝ → ℝ × ℝ` of the initial-value
problem `z' = A z`, `z(0) = (1, 0)`, with `A` the mutagenesis operator: one wild type and no
mutants at time `0`. It is supplied by global existence and uniqueness for homogeneous linear
ODEs. -/
noncomputable def mutagenesisTrajectory (a b u : ℝ) (m n : ℕ) : ℝ → ℝ × ℝ :=
  Classical.choose
    (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
      (fun _ => mutagenesisOperator a b u m n) 0 (1, 0) continuous_const).exists

/-- The wild-type coordinate of the mutagenesis operator applied to a state. -/
private lemma mutagenesisOperator_fst (a b u : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    (mutagenesisOperator a b u m n p).1 = (b * (1 - u) ^ (m + n) - a) * p.1 := by
  simp [mutagenesisOperator]

/-- The mutant coordinate of the mutagenesis operator applied to a state. -/
private lemma mutagenesisOperator_snd (a b u : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    (mutagenesisOperator a b u m n p).2 =
      (b * (1 - u) ^ m * (1 - (1 - u) ^ n)) * p.1 + (b * (1 - u) ^ m - a) * p.2 := by
  simp [mutagenesisOperator]

/-- The trajectory satisfies its defining initial-value problem. -/
private lemma mutagenesisTrajectory_spec (a b u : ℝ) (m n : ℕ) :
    mutagenesisTrajectory a b u m n 0 = (1, 0) ∧
      ∀ t, HasDerivAt (mutagenesisTrajectory a b u m n)
        (mutagenesisOperator a b u m n (mutagenesisTrajectory a b u m n t)) t :=
  Classical.choose_spec
    (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
      (fun _ => mutagenesisOperator a b u m n) 0 (1, 0) continuous_const).exists

/-- The wild-type coordinate satisfies its scalar equation. -/
private lemma hasDerivAt_traj_fst (a b u : ℝ) (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).1)
      ((mutagenesisTrajectory a b u m n t).1 * (b * (1 - u) ^ (m + n) - a)) t := by
  have hspec := (mutagenesisTrajectory_spec a b u m n).2 t
  have hproj : HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).1)
      ((mutagenesisOperator a b u m n (mutagenesisTrajectory a b u m n t)).1) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hspec
  rw [mutagenesisOperator_fst] at hproj
  exact hproj.congr_deriv (by ring)

/-- The mutant coordinate satisfies its scalar equation. -/
private lemma hasDerivAt_traj_snd (a b u : ℝ) (m n : ℕ) (t : ℝ) :
    HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).2)
      ((mutagenesisTrajectory a b u m n t).1 * b * (1 - u) ^ m * (1 - (1 - u) ^ n) +
        (mutagenesisTrajectory a b u m n t).2 * (b * (1 - u) ^ m - a)) t := by
  have hspec := (mutagenesisTrajectory_spec a b u m n).2 t
  have hproj : HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).2)
      ((mutagenesisOperator a b u m n (mutagenesisTrajectory a b u m n t)).2) t :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hspec
  rw [mutagenesisOperator_snd] at hproj
  exact hproj.congr_deriv (by ring)

/-- The total virus satisfies the closed equation, since `q ^ (m + n) = q ^ m * q ^ n`. -/
private lemma hasDerivAt_traj_add (a b u : ℝ) (m n : ℕ) (t : ℝ) :
    HasDerivAt
      (fun t => (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2)
      (((mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2) *
        (b * (1 - u) ^ m - a)) t := by
  have h := (hasDerivAt_traj_fst a b u m n t).add (hasDerivAt_traj_snd a b u m n t)
  refine h.congr_deriv ?_
  rw [pow_add]
  ring

/-- A scalar function with `f 0 = 1` and `f' = c f` everywhere is the exponential. -/
private lemma scalar_exp_of_linear (c : ℝ) (f : ℝ → ℝ) (h0 : f 0 = 1)
    (hf : ∀ t, HasDerivAt f (c * f t) t) (T : ℝ) : f T = Real.exp (c * T) := by
  obtain ⟨g, -, huniq⟩ :=
    ODE.existsUnique_hasDerivAt_eq_continuousLinearMap
      (fun _ : ℝ => c • ContinuousLinearMap.id ℝ ℝ) 0 1 continuous_const
  have hfg : f = g := by
    refine huniq f ⟨h0, fun t => ?_⟩
    simpa using hf t
  have hexp : ∀ t, HasDerivAt (fun t => Real.exp (c * t)) (c * Real.exp (c * t)) t := by
    intro t
    have hlin : HasDerivAt (fun y : ℝ => c * y) c t := hasDerivAt_const_mul c
    have he : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * c) t := hlin.exp
    exact he.congr_deriv (by ring)
  have heg : (fun t => Real.exp (c * t)) = g := by
    refine huniq _ ⟨by simp, fun t => ?_⟩
    simpa using hexp t
  have heq : f = fun t => Real.exp (c * t) := hfg.trans heg.symm
  simpa using congrFun heq T

/-- Initial values, equations and closed forms for the trajectory coordinates. -/
private theorem dynamics_core (a b u : ℝ) (m n : ℕ) :
    (mutagenesisTrajectory a b u m n 0).1 = 1 ∧
      (mutagenesisTrajectory a b u m n 0).2 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).1)
          ((mutagenesisTrajectory a b u m n t).1 * (b * (1 - u) ^ (m + n) - a)) t ∧
        HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).2)
          ((mutagenesisTrajectory a b u m n t).1 * b * (1 - u) ^ m * (1 - (1 - u) ^ n) +
            (mutagenesisTrajectory a b u m n t).2 * (b * (1 - u) ^ m - a)) t ∧
        HasDerivAt
          (fun t =>
            (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2)
          (((mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2) *
            (b * (1 - u) ^ m - a)) t) ∧
      ∀ T : ℝ, 0 ≤ T →
        (mutagenesisTrajectory a b u m n T).1 + (mutagenesisTrajectory a b u m n T).2 =
            Real.exp ((b * (1 - u) ^ m - a) * T) ∧
        (mutagenesisTrajectory a b u m n T).1 =
          Real.exp ((b * (1 - u) ^ (m + n) - a) * T) ∧
        (mutagenesisTrajectory a b u m n T).2 =
          Real.exp ((b * (1 - u) ^ m - a) * T) - Real.exp ((b * (1 - u) ^ (m + n) - a) * T) := by
  have hz0 := (mutagenesisTrajectory_spec a b u m n).1
  have hx0 : (mutagenesisTrajectory a b u m n 0).1 = 1 := by rw [hz0]
  have hy0 : (mutagenesisTrajectory a b u m n 0).2 = 0 := by rw [hz0]
  have hder : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).1)
        ((mutagenesisTrajectory a b u m n t).1 * (b * (1 - u) ^ (m + n) - a)) t ∧
      HasDerivAt (fun t => (mutagenesisTrajectory a b u m n t).2)
        ((mutagenesisTrajectory a b u m n t).1 * b * (1 - u) ^ m * (1 - (1 - u) ^ n) +
          (mutagenesisTrajectory a b u m n t).2 * (b * (1 - u) ^ m - a)) t ∧
      HasDerivAt
        (fun t =>
          (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2)
        (((mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2) *
          (b * (1 - u) ^ m - a)) t :=
    fun t _ =>
      ⟨hasDerivAt_traj_fst a b u m n t, hasDerivAt_traj_snd a b u m n t,
        hasDerivAt_traj_add a b u m n t⟩
  have hxT : ∀ T : ℝ, 0 ≤ T →
      (mutagenesisTrajectory a b u m n T).1 =
        Real.exp ((b * (1 - u) ^ (m + n) - a) * T) := by
    intro T _
    refine scalar_exp_of_linear (b * (1 - u) ^ (m + n) - a)
      (fun t => (mutagenesisTrajectory a b u m n t).1) hx0 ?_ T
    intro t
    exact (hasDerivAt_traj_fst a b u m n t).congr_deriv (by ring)
  have hv0 : (mutagenesisTrajectory a b u m n 0).1 + (mutagenesisTrajectory a b u m n 0).2 = 1 := by
    rw [hx0, hy0, add_zero]
  have hvT : ∀ T : ℝ, 0 ≤ T →
      (mutagenesisTrajectory a b u m n T).1 + (mutagenesisTrajectory a b u m n T).2 =
        Real.exp ((b * (1 - u) ^ m - a) * T) := by
    intro T _
    refine scalar_exp_of_linear (b * (1 - u) ^ m - a)
      (fun t => (mutagenesisTrajectory a b u m n t).1 + (mutagenesisTrajectory a b u m n t).2)
      hv0 ?_ T
    intro t
    exact (hasDerivAt_traj_add a b u m n t).congr_deriv (by ring)
  have hyT : ∀ T : ℝ, 0 ≤ T →
      (mutagenesisTrajectory a b u m n T).2 =
        Real.exp ((b * (1 - u) ^ m - a) * T) - Real.exp ((b * (1 - u) ^ (m + n) - a) * T) := by
    intro T hT
    have h1 := hvT T hT
    have h2 := hxT T hT
    linarith
  exact ⟨hx0, hy0, hder, fun T hT => ⟨hvT T hT, hxT T hT, hyT T hT⟩⟩

/-- With constant replication rate `b`, clearance rate `a`, and per-base fidelity `q = 1 - u`,
ignoring back mutation, let `m` count positions whose mutation is lethal and `n` count further
positions whose mutation produces the mutant of interest. Starting from `x(0) = 1`, `y(0) = 0`,
the wild-type and mutant populations satisfy the coupled equations below, and their sum
`v = x + y` satisfies the closed total-virus equation. At every nonnegative time `T`, the total
and wild-type populations are the stated exponentials, and the mutant population is their
difference. The algebraic statement allows arbitrary real `a`, `b`, and `u`; in particular it
includes the biological range `a ≥ 0`, `b ≥ 0`, and `0 ≤ u ≤ 1`.

Source: G. Lobinska, Y. Pilpel, M. A. Nowak, "Evolutionary safety of lethal mutagenesis driven
by antiviral treatment", PLoS Biology 21 (2023), e3002214, equations (23A)–(23C) and
(25A)–(25C), https://doi.org/10.1371/journal.pbio.3002214. -/
public theorem wildType_mutant_dynamics (a b u : ℝ) (m n : ℕ) :
    let q := 1 - u
    let x := fun t => (mutagenesisTrajectory a b u m n t).1
    let y := fun t => (mutagenesisTrajectory a b u m n t).2
    let v := fun t => x t + y t
    x 0 = 1 ∧ y 0 = 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        HasDerivAt x (x t * (b * q ^ (m + n) - a)) t ∧
        HasDerivAt y (x t * b * q ^ m * (1 - q ^ n) + y t * (b * q ^ m - a)) t ∧
        HasDerivAt v (v t * (b * q ^ m - a)) t) ∧
      (∀ T : ℝ, 0 ≤ T →
        v T = Real.exp ((b * q ^ m - a) * T) ∧
        x T = Real.exp ((b * q ^ (m + n) - a) * T) ∧
        y T = Real.exp ((b * q ^ m - a) * T) - Real.exp ((b * q ^ (m + n) - a) * T))
    := dynamics_core a b u m n

end WantedExt.Biology.WildTypeMutantDynamicsWanted
