/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the Cahn–Hilliard–Darcy model with solute transport

* The unit ball of `ℝᵈ` is a bounded `C³` domain.
* `witnessData` (unit disc, `T = A = B = K = a = 1`, `χ = 2`, `m ≡ 1`, `h ≡ 0`, `Ψ(s) = s²`, zero
  sources, `g ≡ 0`, `φ₀ ≡ 1`) satisfies Assumption 2.1 and the extra bound `|Ψ''| ≤ 2` of the
  Neumann case.
* For data with `h ≡ 0`, zero sources, `g ≡ 0`, `φ₀ ≡ 1` and `A Ψ'(1) = χ`, the constant state
  `φ ≡ 1`, `μ ≡ 0`, `σ ≡ 1`, `v ≡ 0`, `q ≡ 0` (or `p ≡ 0`) is a weak solution for all three
  closures. This simultaneous witness is degenerate: it is stationary, carries no velocity, and
  its nutrient is never consumed.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.CahnHilliardDarcySolute

open MeasureTheory Filter Topology Set
open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (MemH1On)

/-- The unit ball of `ℝᵈ` is a bounded `C³` domain, with defining function `‖x‖² - 1`. -/
theorem isBoundedC3Domain_ball (d : ℕ) : IsBoundedC3Domain (Metric.ball (0 : E d) 1) := by
  refine ⟨Metric.isOpen_ball, (convex_ball 0 1).isConnected (Metric.nonempty_ball.2 one_pos),
    Metric.isBounded_ball, fun x₀ hx₀ => ?_⟩
  rw [frontier_ball (0 : E d) one_ne_zero] at hx₀
  have hn : ‖x₀‖ = 1 := by simpa using hx₀
  refine ⟨1, one_pos, fun x => ‖x‖ ^ 2 - 1, (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · intro h
    have hd : HasFDerivAt (fun x : E d => ‖x‖ ^ 2 - 1) (2 • innerSL ℝ x₀) x₀ :=
      (hasStrictFDerivAt_norm_sq x₀).hasFDerivAt.sub_const 1
    have := congrArg (fun L => L x₀) (hd.fderiv.symm.trans h)
    simp [hn] at this
  · ext x
    simp only [mem_inter_iff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by nlinarith [norm_nonneg x]⟩
    · rintro ⟨h2, h1⟩
      refine ⟨?_, h2⟩
      nlinarith [norm_nonneg x]

/-- Data on the unit disc: `T = A = B = K = a = 1`, `χ = 2`, `m ≡ 1`, `h ≡ 0`, `Ψ(s) = s²`,
zero sources, `g ≡ 0` and `φ₀ ≡ 1`. -/
noncomputable def witnessData : Data 2 where
  Ω := Metric.ball 0 1
  T := 1
  A := 1
  B := 1
  χ := 2
  K := 1
  a := 1
  m := fun _ => 1
  h := fun _ => 0
  Ψ := fun s => s ^ 2
  bv := fun _ => 0
  bφ := fun _ => 0
  fv := fun _ => 0
  fφ := fun _ => 0
  g := fun _ _ => 0
  φ₀ := fun _ => 1

theorem deriv_sq : deriv (fun s : ℝ => s ^ 2) = fun s => 2 * s := by
  funext s
  simp

theorem deriv_two_mul : deriv (fun s : ℝ => 2 * s) = fun _ => 2 := by
  funext s
  simp

theorem deriv_deriv_sq : deriv (deriv fun s : ℝ => s ^ 2) = fun _ => 2 := by
  rw [deriv_sq, deriv_two_mul]

/-- Constants with zero weak gradient lie in `H¹` of a set of finite measure. -/
theorem memH1On_const {d : ℕ} {Ω : Set (E d)} (hΩ : volume Ω ≠ ⊤) (c : ℝ) :
    MemH1On Ω (fun _ => c) := by
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩ
  refine ⟨memLp_const c, fun i => ⟨fun _ => 0, MemLp.zero, fun ψ hψ => ?_⟩⟩
  simp [integral_const_mul, integral_partialDeriv_eq_zero hψ i]

/-- `witnessData` satisfies Assumption 2.1. -/
theorem witnessData_satisfiesAssumption : witnessData.SatisfiesAssumption := by
  refine ⟨Or.inl rfl, isBoundedC3Domain_ball 2, by norm_num [witnessData],
    by norm_num [witnessData], by norm_num [witnessData], by norm_num [witnessData],
    by norm_num [witnessData], by norm_num [witnessData], MemLp.zero,
    memH1On_const measure_ball_lt_top.ne 1, ⟨continuous_const, 1, 1, one_pos, fun _ => by
      simp [witnessData]⟩, ⟨continuous_const, fun _ => by simp [witnessData]⟩, ?_,
    ⟨continuous_const, continuous_const, continuous_const, continuous_const, 0, fun _ => by
      simp [witnessData]⟩⟩
  refine ⟨by simpa [witnessData] using (contDiff_id (𝕜 := ℝ)).pow 2, fun s => sq_nonneg s,
    0, ⟨le_rfl, by norm_num⟩, 1, 1, 2, 1, one_pos, one_pos, two_pos, one_pos, fun s => ?_⟩
  simp only [witnessData, deriv_sq, deriv_two_mul, Real.rpow_zero]
  refine ⟨by linarith, by norm_num, ?_⟩
  rw [abs_mul, abs_two]
  nlinarith [sq_abs s, abs_nonneg s, sq_nonneg (|s| - 1)]

/-- `witnessData` also has the bounded second derivative `|Ψ''| ≤ 2` of the Neumann case. -/
theorem witnessData_bounded_second_deriv : ∃ C : ℝ, ∀ s, |deriv (deriv witnessData.Ψ) s| ≤ C :=
  ⟨2, fun s => by simp [witnessData, deriv_sq]⟩

private theorem integralVanishesOn_of_forall {d : ℕ} {Ω : Set (E d)} {F : E d → ℝ}
    (hF : ∀ x, F x = 0) : IntegralVanishesOn Ω F := by
  have : F = fun _ => 0 := funext hF
  subst this
  exact ⟨integrableOn_zero, by simp⟩

private theorem single_ne_zero {d : ℕ} (i : Fin d) : (Pi.single i 1 : Fin d → ℕ) ≠ 0 := by
  intro h
  simpa using congrFun h i

variable {d : ℕ} (D : Data d)

/-- The constant state satisfies the common part of the weak formulations. -/
theorem commonPart_const (hΩ : volume D.Ω ≠ ⊤) (hh : ∀ s, D.h s = 0)
    (hφ₀ : D.φ₀ = fun _ => 1) (hμ : D.A * deriv D.Ψ 1 = D.χ) :
    D.CommonPart (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ _ => 0)
      (fun α _ _ => if α = 0 then 1 else 0) (fun α _ _ => if α = 0 then 0 else 0) := by
  have : IsFiniteMeasure (volume.restrict D.Ω) := isFiniteMeasure_restrict.2 hΩ
  have hσ : (fun t x => (fun _ _ => (1 : ℝ)) t x - 1 : ℝ → E d → ℝ) = fun _ _ => 0 := by
    funext t x
    simp
  refine ⟨memLpSobolevOn_const hΩ _ _ _ _, memLpSobolevOn_const hΩ _ _ _ _,
    fun _ => MemLp.zero, ?_, ae_of_all _ fun t => ?_, ⟨fun _ _ => memLp_const _,
      fun t _ => (tendsto_congr fun s => by simp).2 tendsto_const_nhds, by rw [hφ₀]⟩,
    ae_of_all _ fun _ => by norm_num, ae_of_all _ fun t => ⟨fun ζ G _ => ?_, fun ξ G _ _ => ?_⟩⟩
  · rw [hσ]
    exact memLpSobolevOn_const hΩ _ _ _ _
  · simpa using memH10On_zero D.Ω
  · refine integralVanishesOn_of_forall fun x => ?_
    simp only [single_ne_zero, ite_false, zero_mul, Finset.sum_const_zero, mul_zero, sub_zero,
      zero_add, mul_one]
    rw [hμ]
    ring
  · refine integralVanishesOn_of_forall fun x => ?_
    simp [hh]

/-- The constant state is a weak solution for the Dirichlet closure. -/
theorem isDirichletWeakSolution_const (hΩ : volume D.Ω ≠ ⊤) (hh : ∀ s, D.h s = 0)
    (hbv : ∀ s, D.bv s = 0) (hbφ : ∀ s, D.bφ s = 0) (hfv : ∀ s, D.fv s = 0)
    (hfφ : ∀ s, D.fφ s = 0) (hφ₀ : D.φ₀ = fun _ => 1) (hμ : D.A * deriv D.Ψ 1 = D.χ) :
    D.IsDirichletWeakSolution (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ _ => 0) := by
  refine ⟨_, fun α _ _ => if α = 0 then 0 else 0, _, fun α _ _ => if α = 0 then 0 else 0,
    fun _ _ => 0, commonPart_const D hΩ hh hφ₀ hμ,
    isDualTimeDeriv_const _ _ _ _ (fun _ => 1), memLpSobolevOn_const hΩ _ _ _ _,
    memLpSobolevOn_const hΩ _ _ _ _, ae_of_all _ fun _ => memH10On_zero D.Ω,
    ae_of_all _ fun t => ⟨fun ζ G _ => ?_, fun ξ G _ _ => ?_, fun y _ => ?_⟩⟩
  · have hF := integralVanishesOn_of_forall (Ω := D.Ω) (F := fun x =>
      ∑ i, D.m ((fun _ _ => (1 : ℝ)) t x) * (fun (α : Fin d → ℕ) (_ : ℝ) (_ : E d) =>
        if α = 0 then (0 : ℝ) else 0) (Pi.single i 1) t x * G i x -
      (fun _ _ => (1 : ℝ)) t x * ∑ i, (fun _ _ _ => (0 : ℝ)) i t x * G i x -
      D.sourcePhase ((fun _ _ => (1 : ℝ)) t x) ((fun _ _ => (1 : ℝ)) t x) * ζ x)
      fun x => by simp [Data.sourcePhase, hbφ, hfφ]
    exact ⟨hF.1, by simpa using hF.2⟩
  · refine integralVanishesOn_of_forall fun x => ?_
    simp [Data.sourceVel, hbv, hfv]
  · refine integralVanishesOn_of_forall fun x => ?_
    simp

/-- The constant state satisfies the Darcy identities of the Robin pressure condition. -/
theorem robinDarcy_const (hbv : ∀ s, D.bv s = 0) (hfv : ∀ s, D.fv s = 0)
    (hg : D.g = fun _ _ => 0) (t : ℝ) :
    D.RobinDarcy (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ _ => 0)
      (fun α _ _ => if α = 0 then 1 else 0) (fun α _ _ => if α = 0 then 0 else 0) t := by
  refine ⟨fun ζ G τ _ _ => ?_, fun y _ => ?_⟩
  · have hF := integralVanishesOn_of_forall (Ω := D.Ω) (F := fun x =>
      ∑ i, D.K * (fun (α : Fin d → ℕ) (_ : ℝ) (_ : E d) => if α = 0 then (0 : ℝ) else 0)
        (Pi.single i 1) t x * G i x -
      D.sourceVel ((fun _ _ => (1 : ℝ)) t x) ((fun _ _ => (1 : ℝ)) t x) * ζ x -
      D.K * ((fun _ _ => (0 : ℝ)) t x + D.χ * (fun _ _ => (1 : ℝ)) t x) *
        ∑ i, (fun (α : Fin d → ℕ) (_ : ℝ) (_ : E d) => if α = 0 then (1 : ℝ) else 0)
          (Pi.single i 1) t x * G i x)
      fun x => by simp [Data.sourceVel, hbv, hfv]
    refine ⟨hF.1, by simp [hg], ?_⟩
    simpa [hg] using hF.2
  · refine integralVanishesOn_of_forall fun x => ?_
    simp

/-- The constant state is a weak solution for the Robin closure. -/
theorem isRobinWeakSolution_const (hΩ : volume D.Ω ≠ ⊤) (hh : ∀ s, D.h s = 0)
    (hbv : ∀ s, D.bv s = 0) (hbφ : ∀ s, D.bφ s = 0) (hfv : ∀ s, D.fv s = 0)
    (hfφ : ∀ s, D.fφ s = 0) (hg : D.g = fun _ _ => 0) (hφ₀ : D.φ₀ = fun _ => 1)
    (hμ : D.A * deriv D.Ψ 1 = D.χ) :
    D.IsRobinWeakSolution (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ _ => 0) := by
  refine ⟨_, fun α _ _ => if α = 0 then 0 else 0, _, fun α _ _ => if α = 0 then 0 else 0,
    fun _ _ => 0, fun _ _ => 0, commonPart_const D hΩ hh hφ₀ hμ,
    isDualTimeDeriv_const _ _ _ _ (fun _ => 1), memLpSobolevOn_const hΩ _ _ _ _,
    ae_of_all _ fun _ => memH10On_zero D.Ω, memLpSobolevOn_const hΩ _ _ _ _, MemLp.zero,
    ae_of_all _ fun _ => isTraceOn_zero D.Ω,
    ae_of_all _ fun t => ⟨fun ξ G _ _ => ?_, robinDarcy_const D hbv hfv hg t⟩⟩
  have hF := integralVanishesOn_of_forall (Ω := D.Ω) (F := fun x =>
    ∑ i, D.m ((fun _ _ => (1 : ℝ)) t x) * (fun (α : Fin d → ℕ) (_ : ℝ) (_ : E d) =>
      if α = 0 then (0 : ℝ) else 0) (Pi.single i 1) t x * G i x -
    (fun _ _ => (1 : ℝ)) t x * ∑ i, (fun _ _ _ => (0 : ℝ)) i t x * G i x -
    D.sourcePhase ((fun _ _ => (1 : ℝ)) t x) ((fun _ _ => (1 : ℝ)) t x) * ξ x)
    fun x => by simp [Data.sourcePhase, hbφ, hfφ]
  exact ⟨hF.1, by simpa using hF.2⟩

/-- The constant state is a weak solution for the Neumann closure. -/
theorem isNeumannWeakSolution_const (hΩ : volume D.Ω ≠ ⊤) (hh : ∀ s, D.h s = 0)
    (hbv : ∀ s, D.bv s = 0) (hbφ : ∀ s, D.bφ s = 0) (hfv : ∀ s, D.fv s = 0)
    (hfφ : ∀ s, D.fφ s = 0) (hg : D.g = fun _ _ => 0) (hφ₀ : D.φ₀ = fun _ => 1)
    (hμ : D.A * deriv D.Ψ 1 = D.χ) :
    D.IsNeumannWeakSolution (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
      (fun _ _ _ => 0) := by
  refine ⟨_, fun α _ _ => if α = 0 then 0 else 0, _, fun α _ _ => if α = 0 then 0 else 0,
    fun _ _ => 0, fun _ _ => 0, commonPart_const D hΩ hh hφ₀ hμ,
    isDualTimeDeriv_const _ _ _ _ (fun _ => 1), memLpSobolevOn_const hΩ _ _ _ _,
    memLpSobolevOn_const hΩ _ _ _ _, MemLp.zero, ae_of_all _ fun _ => isTraceOn_zero D.Ω,
    ae_of_all _ fun t => ⟨fun ζ G _ => ?_, robinDarcy_const D hbv hfv hg t⟩⟩
  have hF := integralVanishesOn_of_forall (Ω := D.Ω) (F := fun x =>
    ∑ i, D.m ((fun _ _ => (1 : ℝ)) t x) * (fun (α : Fin d → ℕ) (_ : ℝ) (_ : E d) =>
      if α = 0 then (0 : ℝ) else 0) (Pi.single i 1) t x * G i x +
    (∑ i, (fun (α : Fin d → ℕ) (_ : ℝ) (_ : E d) => if α = 0 then (1 : ℝ) else 0)
      (Pi.single i 1) t x * (fun _ _ _ => (0 : ℝ)) i t x) * ζ x +
    D.sourceVel ((fun _ _ => (1 : ℝ)) t x) ((fun _ _ => (1 : ℝ)) t x) *
      (fun _ _ => (1 : ℝ)) t x * ζ x -
    D.sourcePhase ((fun _ _ => (1 : ℝ)) t x) ((fun _ _ => (1 : ℝ)) t x) * ζ x)
    fun x => by simp [Data.sourceVel, Data.sourcePhase, hbv, hfv, hbφ, hfφ]
  exact ⟨hF.1, by simpa using hF.2⟩

/-- With `witnessData`, the constant state `φ ≡ 1`, `μ ≡ 0`, `σ ≡ 1`, `v ≡ 0` with zero pressure
is a weak solution for the Dirichlet, Robin and Neumann closures. -/
theorem witnessData_constant_state :
    witnessData.IsDirichletWeakSolution (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 0) (fun _ _ _ => 0) ∧
    witnessData.IsRobinWeakSolution (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 0) (fun _ _ _ => 0) ∧
    witnessData.IsNeumannWeakSolution (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1)
      (fun _ _ => 0) (fun _ _ _ => 0) := by
  have hΩ : volume witnessData.Ω ≠ ⊤ := measure_ball_lt_top.ne
  have hμ : witnessData.A * deriv witnessData.Ψ 1 = witnessData.χ := by
    simp only [witnessData, deriv_sq]
    norm_num
  exact ⟨isDirichletWeakSolution_const witnessData hΩ (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl hμ,
    isRobinWeakSolution_const witnessData hΩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) rfl rfl hμ,
    isNeumannWeakSolution_const witnessData hΩ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) rfl rfl hμ⟩

end DomainsTest.Biology.CancerGenomics.CahnHilliardDarcySolute
