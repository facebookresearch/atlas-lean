/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-!
# The weak-kernel memory model is a Keller-Segel system

Wang and Salmaniw study movement driven by a remembered density: on a smooth
bounded domain the population `u` obeys
`∂ₜu = d₁ Δu + d₂ ∇·(u ∇v) + f(u)` with Neumann conditions, where the
perceived density `v` is the space-time convolution of `u` with the Neumann
heat kernel of diffusivity `d₃` and the weak temporal kernel
`G_w(t) = τ⁻¹ e^{-t/τ}`. Their Lemma A.1 is the linear chain trick for a
space-time kernel: differentiating `v` in time turns the convolution into the
equation `∂ₜv = d₃ Δv + τ⁻¹ (u - v)`, so the memory model is the
Keller-Segel-type system

`∂ₜu = d₁ Δu + d₂ ∇·(u ∇v) + f(u)`, `∂ₜv = d₃ Δv + τ⁻¹ (u - v)`,

with the initial datum for `v` read off the history, and conversely a
solution of the system on all of `ℝ` gives a solution of the memory model
whose history is its own past.

The domain, its Neumann boundary conditions and the heat kernel are not in
the repository: `MathlibExt.Analysis.PDE.HeatKernel` has the fundamental
solution on a whole inner product space, not the Neumann kernel of a bounded
domain, and nothing carries Neumann boundary data. The Neumann heat semigroup
is therefore *characterized* here rather than constructed, by exactly the
three facts the source's differentiation uses: `IsHeatSemigroup d₃ Δ S` says
that `S 0` is the identity, that `t ↦ S t h` solves the heat equation
`∂ₜ = d₃ Δ` for every datum `h`, and that `S` has the semigroup property.
`isHeatSemigroup_const` shows the bundle is satisfiable — on the zero
Laplacian the constant semigroup satisfies it, and the statements below then
say the classical linear chain trick — so none of them is vacuous.

The movement equation for `u` is the same on both sides of the equivalence
and is untouched by the source's lemma, so it does not appear here: what the
lemma says is exactly that the convolution and the second equation of the
system describe the same `v`.

Sources: Hao Wang and Yurij Salmaniw, "Open problems in PDE models for
knowledge-based animal movement via nonlocal perception and cognitive
mapping", Journal of Mathematical Biology 86 (2023), article 71,
https://doi.org/10.1007/s00285-023-01905-9: Section 2.3.2 with Equations
(2.26) to (2.28) and Appendix A, Lemma A.1.
-/

namespace WantedExt.Biology.PopulationDynamics.WeakKernelMemoryWanted

open Filter Topology

variable {X : Type*}

/-- The Neumann heat semigroup of diffusivity `d₃` for the Laplacian `Δ`, as
the data the source's computation uses: `S t h` is the solution at time `t`
of the heat equation with datum `h`, it starts at `h`, and it composes. -/
structure IsHeatSemigroup (d₃ : ℝ) (Δ : (X → ℝ) → X → ℝ)
    (S : ℝ → (X → ℝ) → X → ℝ) : Prop where
  start : ∀ h, S 0 h = h
  heat : ∀ h, ∀ t > (0 : ℝ), ∀ x,
    HasDerivAt (fun s => S s h x) (d₃ * Δ (S t h) x) t
  semigroup : ∀ h, ∀ t ≥ (0 : ℝ), ∀ s ≥ (0 : ℝ), S (t + s) h = S t (S s h)

/-- The hypotheses of `IsHeatSemigroup` are satisfiable: with the zero
Laplacian the constant semigroup `S t h = h` satisfies all three, so the
statements below are about a nonempty class of data. -/
theorem isHeatSemigroup_const (d₃ : ℝ) :
    IsHeatSemigroup (X := X) d₃ (fun _ _ => 0) (fun _ h => h) where
  start := fun _ => rfl
  heat := fun h t _ x => by simpa using hasDerivAt_const t (h x)
  semigroup := fun _ _ _ _ _ => rfl

/-- The perceived density of the weak-kernel memory model: the convolution of
the past of `u` with the Neumann heat kernel of diffusivity `d₃` and the weak
temporal kernel `τ⁻¹ e^{-t/τ}`, written through the heat semigroup `S`. -/
def IsPerceivedDensity (τ : ℝ) (S : ℝ → (X → ℝ) → X → ℝ) (u v : ℝ → X → ℝ) :
    Prop :=
  ∀ t x, v t x =
    ∫ s in Set.Iic t, τ⁻¹ * Real.exp (-(t - s) / τ) * S (t - s) (u s) x

/-- The second equation of the Keller-Segel-type system,
`∂ₜv = d₃ Δv + τ⁻¹ (u - v)`. -/
def IsKellerSegelMemory (d₃ τ : ℝ) (Δ : (X → ℝ) → X → ℝ) (u v : ℝ → X → ℝ) :
    Prop :=
  ∀ t x, HasDerivAt (fun s => v s x) (d₃ * Δ (v t) x + τ⁻¹ * (u t x - v t x)) t

/-- **The memory model is the Keller-Segel system** (Wang and Salmaniw,
Lemma A.1). If the perceived density `v` is the space-time convolution of the
past of `u` with the Neumann heat kernel and the weak temporal kernel, then
`v` solves `∂ₜv = d₃ Δv + τ⁻¹ (u - v)`, so `(u, v)` solves the
Keller-Segel-type system whenever `u` solves the movement equation.

Source: H. Wang and Y. Salmaniw, "Open problems in PDE models for
knowledge-based animal movement via nonlocal perception and cognitive
mapping", J. Math. Biol. 86 (2023), article 71, Appendix A, Lemma A.1, with
Equations (2.26) to (2.28) of Section 2.3.2. -/
theorem_wanted isKellerSegelMemory_of_isPerceivedDensity (d₃ τ : ℝ)
    (hd : 0 < d₃) (hτ : 0 < τ) (Δ : (X → ℝ) → X → ℝ)
    (S : ℝ → (X → ℝ) → X → ℝ) (hS : IsHeatSemigroup d₃ Δ S) (u v : ℝ → X → ℝ)
    (hv : IsPerceivedDensity τ S u v) :
    IsKellerSegelMemory d₃ τ Δ u v

/-- **The Keller-Segel system is the memory model** (Wang and Salmaniw, Lemma
A.1). Conversely, a pair `(u, v)` solving the second equation of the
Keller-Segel-type system for every time, with `v` vanishing in the distant
past, has `v` equal to the space-time convolution of the past of `u`, so `u`
solves the memory model with its own past as history.

Source: H. Wang and Y. Salmaniw, "Open problems in PDE models for
knowledge-based animal movement via nonlocal perception and cognitive
mapping", J. Math. Biol. 86 (2023), article 71, Appendix A, Lemma A.1, with
Equations (2.26) to (2.28) of Section 2.3.2. -/
theorem_wanted isPerceivedDensity_of_isKellerSegelMemory (d₃ τ : ℝ)
    (hd : 0 < d₃) (hτ : 0 < τ) (Δ : (X → ℝ) → X → ℝ)
    (S : ℝ → (X → ℝ) → X → ℝ) (hS : IsHeatSemigroup d₃ Δ S) (u v : ℝ → X → ℝ)
    (hv : IsKellerSegelMemory d₃ τ Δ u v)
    (hpast : ∀ x, Tendsto (fun t => v t x) atBot (𝓝 0)) :
    IsPerceivedDensity τ S u v

/-- **Steady states correspond** (Wang and Salmaniw, Lemma A.1). A pair that
does not change in time solves the second equation of the Keller-Segel-type
system exactly when `v` is the perceived density of the constant past of `u`,
which for a steady state is `d₃ Δv + τ⁻¹ (u - v) = 0`.

Source: H. Wang and Y. Salmaniw, "Open problems in PDE models for
knowledge-based animal movement via nonlocal perception and cognitive
mapping", J. Math. Biol. 86 (2023), article 71, Appendix A, Lemma A.1. -/
theorem_wanted steadyState_iff (d₃ τ : ℝ) (hd : 0 < d₃) (hτ : 0 < τ)
    (Δ : (X → ℝ) → X → ℝ) (S : ℝ → (X → ℝ) → X → ℝ)
    (hS : IsHeatSemigroup d₃ Δ S) (u₀ v₀ : X → ℝ) :
    IsKellerSegelMemory d₃ τ Δ (fun _ => u₀) (fun _ => v₀) ↔
      ∀ x, d₃ * Δ v₀ x + τ⁻¹ * (u₀ x - v₀ x) = 0

end WantedExt.Biology.PopulationDynamics.WeakKernelMemoryWanted
