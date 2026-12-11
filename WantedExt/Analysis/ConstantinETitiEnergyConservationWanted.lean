/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

public section

namespace WantedExt.Analysis.ConstantinETitiEnergyConservationWanted

open MeasureTheory Set Filter
open scoped ENNReal Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

def periodicBox : Set E := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}

noncomputable def periodicVolume : Measure E := volume.restrict periodicBox

def IsSpatiallyPeriodic {F : Type*} (v : E → F) : Prop :=
  ∀ i : Fin 3, Function.Periodic v (EuclideanSpace.single i 1)

def MemL3Besov (T α : ℝ) (u : ℝ → E → E) : Prop :=
  ∃ m : ℕ, α < (m : ℝ) ∧ ∃ b : ℝ → ℝ,
    MemLp b 3 (volume.restrict (Icc 0 T)) ∧
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      MemLp (u t) 3 periodicVolume ∧
      eLpNorm (u t) 3 periodicVolume ≤ ENNReal.ofReal (b t) ∧
      ∀ h : E, 0 < ‖h‖ → ‖h‖ ≤ 1 →
        MemLp ((fwdDiff h)^[m] (u t)) 3 periodicVolume ∧
        eLpNorm ((fwdDiff h)^[m] (u t)) 3 periodicVolume ≤
          ENNReal.ofReal (b t * ‖h‖ ^ α)

def MemContinuousL2 (T : ℝ) (u : ℝ → E → E) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (u t) 2 periodicVolume) ∧
  ∀ t ∈ Icc 0 T,
    Tendsto (fun s => eLpNorm (fun x => u s x - u t x) 2 periodicVolume)
      (𝓝[Icc 0 T] t) (𝓝 0)

def IsPeriodicTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : ℝ) (φ : ℝ × E → F) : Prop :=
  ContDiff ℝ (↑(⊤ : ℕ∞)) φ ∧
  (∀ t : ℝ, IsSpatiallyPeriodic (fun x => φ (t, x))) ∧
  ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo 0 T ∧
    ∀ t : ℝ, t ∉ K → ∀ x : E, φ (t, x) = 0

noncomputable def spatialDivergence (φ : ℝ × E → E) (t : ℝ) (x : E) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ (fun y => φ (t, y)) x (EuclideanSpace.single i 1)) i

def IsWeaklyDivergenceFree (T : ℝ) (u : ℝ → E → E) : Prop :=
  ∀ ψ : ℝ × E → ℝ, IsPeriodicTest T ψ →
    (∫ t in Ioo 0 T, ∫ x in periodicBox,
      ∑ i : Fin 3, u t x i *
        fderiv ℝ (fun y => ψ (t, y)) x (EuclideanSpace.single i 1)) = 0

def IsWeakEulerSolution (T : ℝ) (u : ℝ → E → E) : Prop :=
  ∀ φ : ℝ × E → E, IsPeriodicTest T φ →
    (∀ t : ℝ, ∀ x : E, spatialDivergence φ t x = 0) →
    (∫ t in Ioo 0 T, ∫ x in periodicBox,
      (∑ i : Fin 3, u t x i * (fderiv ℝ (fun s => φ (s, x)) t 1) i) +
      ∑ i : Fin 3, ∑ j : Fin 3, u t x i * u t x j *
        (fderiv ℝ (fun y => φ (t, y)) x (EuclideanSpace.single j 1)) i) = 0

noncomputable def kineticEnergy (u : ℝ → E → E) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in periodicBox, ‖u t x‖ ^ 2

/-- **Constantin–E–Titi energy conservation above the Onsager one-third threshold.**
Let `T > 0` and `α > 1/3`. A distributional solution of the three-dimensional periodic
incompressible Euler equations in `L³([0,T]; B^α_{3,∞}) ∩ C([0,T]; L²)` conserves
`E(t) = (1/2) ∫_[0,1]³ ‖u(t,x)‖² dx`: `E(t) = E(0)` for every `0 ≤ t < T`.

The torus is represented by unit-periodic functions on `ℝ³`, integrated over `[0,1]³`
with Lebesgue measure. `MemL3Besov` uses the inhomogeneous finite-difference convention:
for some integer `m > α`, the spatial `L³` norm and
`sup_{0 < ‖h‖ ≤ 1} ‖Δ_h^m u(t)‖_{L³} / ‖h‖^α` have a common measurable `L³` time
majorant. `MemContinuousL2` requires spatial `L²` membership at every time and strong
`L²` continuity on the closed time interval. Joint almost-everywhere strong measurability
is explicit. Weak divergence freedom is tested against smooth periodic scalar functions;
weak momentum balance is tested against smooth periodic divergence-free vector fields.
Both kinds of test functions have compact time support inside `(0,T)`, so pressure is
eliminated in the usual solenoidal formulation.

Source: P. Constantin, W. E, and E. S. Titi, _Onsager's conjecture on the energy conservation
for solutions of Euler's equation_, Commun. Math. Phys. 165(1) (1994), 207–209, Theorem,
https://doi.org/10.1007/bf02099744. -/
theorem_wanted constantin_e_titi_energy_conservation
    (T α : ℝ) (u : ℝ → E → E)
    (hT : 0 < T) (hα : (1 / 3 : ℝ) < α)
    (hperiodic : ∀ t ∈ Icc 0 T, IsSpatiallyPeriodic (u t))
    (hmeas : AEStronglyMeasurable (fun z : ℝ × E => u z.1 z.2)
      ((volume.restrict (Icc 0 T)).prod periodicVolume))
    (hbesov : MemL3Besov T α u)
    (hcontinuous : MemContinuousL2 T u)
    (hdiv : IsWeaklyDivergenceFree T u)
    (heuler : IsWeakEulerSolution T u) :
    ∀ t ∈ Ico 0 T, kineticEnergy u t = kineticEnergy u 0

end WantedExt.Analysis.ConstantinETitiEnergyConservationWanted
