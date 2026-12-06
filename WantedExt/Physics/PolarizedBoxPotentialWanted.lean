/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Circuits.BoxTerminalFlux
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Potential of a polarized box -/

open MeasureTheory
open PhyslibExt.Circuits.BoxTerminalFlux

namespace WantedExt.Physics

/-- Outside a closed axis-aligned box, the potential of a continuously differentiable
polarization equals the potential of its volume charge `ρpol = -div P` and surface charge
`σpol = P · n`. The total polarization charge is zero. Distance and the dot product are
Euclidean, while coordinates and Lebesgue measure use the box-flux interface. Surface integrals
sum the six oriented face integrals, with `σpol` given by `boxNormalDensity`. The assumption
`a ≤ b` includes degenerate boxes; coincident faces retain their opposite orientations.
All densities occurring in these integrals are integrable under the stated regularity.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 10-3, Eqs. (10.12) and (10.16), Section 10-4,
and Section 36-1, Eqs. (36.1)–(36.2). -/
public theorem_wanted polarized_box_potential
    (a b : Fin 3 → ℝ) (hab : a ≤ b)
    (P : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (U : Set (Fin 3 → ℝ)) (hU : IsOpen U) (hVU : Set.Icc a b ⊆ U)
    (hP : ContDiffOn ℝ 1 P U) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    let V := Set.Icc a b
    let r : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun x y => ‖WithLp.toLp 2 (x - y)‖
    let ρpol : (Fin 3 → ℝ) → ℝ := fun y => -fderivDivergence (fderiv ℝ P) y
    let σpol := boxNormalDensity a b P
    let dipole : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun x y => (∑ i : Fin 3, P y i * (x i - y i)) / r x y ^ 3
    let φ : (Fin 3 → ℝ) → ℝ := fun x =>
      (1 / (4 * Real.pi * ε₀)) * ∫ y in V, dipole x y
    IntegrableOn ρpol V ∧
    (∀ f : Fin 6, IntegrableOn (σpol f) (boxFaceDomain a b f)) ∧
    (∀ x : Fin 3 → ℝ, x ∉ V →
      IntegrableOn (dipole x) V ∧
      IntegrableOn (fun y => ρpol y / r x y) V ∧
      (∀ f : Fin 6, IntegrableOn
        (fun u => σpol f u / r x (boxFaceEmbed a b f u)) (boxFaceDomain a b f)) ∧
      φ x = (1 / (4 * Real.pi * ε₀)) *
        ((∫ y in V, ρpol y / r x y) +
          ∑ f : Fin 6, boxOutwardFlux a b (fun y => (1 / r x y) • P y) f)) ∧
    (∫ y in V, ρpol y) + (∑ f : Fin 6, boxOutwardFlux a b P f) = 0

end WantedExt.Physics
