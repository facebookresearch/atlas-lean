/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator

@[expose] public section

namespace MathlibExt.Analysis.VolterraPrimitiveEquationWanted

open intervalIntegral
open MathlibExt.Analysis.FunctionalAnalysis.VolterraOperator

/-- **Primitive of a Volterra function.** For a bounded continuous real function $f$ on
$[0, 1]$, its primitive is the function $x \mapsto \int_0^x \tilde f(t)\,dt$ on $\mathbb{R}$, where
$\tilde f(t) = f(\max(0, \min(t, 1)))$ is the extension of $f$ by clamping. On $[0, 1]$ this
agrees with the Volterra operator $Vf$. -/
noncomputable def volterraPrimitive (f : VolterraSpace) : ℝ → ℝ :=
  fun x => ∫ t in (0 : ℝ)..x, volterraExtend f t

/-- **First-order equation for the primitive.** Fix a continuous real function $g$ on $[0, 1]$.
Solving $f + Vf = g$ for $f \in C([0, 1], \mathbb{R})$ is equivalent to solving
$F'(x) + F(x) = g(x)$ with $F(0) = 0$ for $F \in C^1([0, 1], \mathbb{R})$, using one-sided
derivatives at the endpoints. The correspondence sends $f$ to its primitive $F = Vf$ and sends
$F$ back to $f = F'$.

Here $g$ and $f$ are bounded continuous functions on $[0, 1]$ (which represent continuous
functions since $[0, 1]$ is compact), $F : \mathbb{R} \to \mathbb{R}$ is continuously
differentiable on $[0, 1]$, and derivatives are taken within $[0, 1]$ (one-sided at the
endpoints). If $f$ solves the integral equation then its primitive is $C^1$ and solves the
differential equation with derivative $f$; conversely, if $F$ is $C^1$ and solves the
differential equation with derivative $f$ then $f$ solves the integral equation and $F$ agrees
with $Vf$ on $[0, 1]$.

Source: J. K. Hunter and B. Nachtergaele, *Applied Analysis*, Chapter 5, World Scientific,
§5.3, Example 5.29, p. 104, reduction of the equation for the identity plus (5.11) to the
initial value problem (https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=15). -/
public theorem_wanted volterra_eq_iff_primitive_equation (g : VolterraSpace) :
  (∀ f : VolterraSpace, f + volterraOperator f = g →
    ContDiffOn ℝ 1 (volterraPrimitive f) (Set.Icc (0 : ℝ) 1) ∧
    volterraPrimitive f 0 = 0 ∧
    ∀ x : ℝ, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (volterraPrimitive f) (f ⟨x, hx⟩) (Set.Icc (0 : ℝ) 1) x ∧
      f ⟨x, hx⟩ + volterraPrimitive f x = g ⟨x, hx⟩)
  ∧
  (∀ F : ℝ → ℝ, ∀ f : VolterraSpace,
    ContDiffOn ℝ 1 F (Set.Icc (0 : ℝ) 1) → F 0 = 0 →
    (∀ x : ℝ, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt F (f ⟨x, hx⟩) (Set.Icc (0 : ℝ) 1) x ∧
      f ⟨x, hx⟩ + F x = g ⟨x, hx⟩) →
    f + volterraOperator f = g ∧
    ∀ x : ℝ, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, F x = (volterraOperator f) ⟨x, hx⟩)

end MathlibExt.Analysis.VolterraPrimitiveEquationWanted
