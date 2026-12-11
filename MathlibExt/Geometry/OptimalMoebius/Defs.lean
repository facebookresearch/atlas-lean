/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Paper Moebius bands: shared definitions

Shared vocabulary for the proof of Schwartz's theorem that a smooth embedded paper Moebius
band has aspect ratio greater than $\sqrt{3}$ (R. E. Schwartz, *The optimal paper Moebius
band*, Ann. of Math. 201 (2025)).

The band is the strip $[0,1] \times \mathbb{R}$ modulo the glide reflection
$(x, y) \mapsto (1 - x, y + a)$. A *ruling* is a segment from $(0, y_0)$ to $(1, y_1)$ on
which the map is affine; its image is a straight segment (a bend in Schwartz's terminology).
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Unit strip.** The set of $(x, y) \in \mathbb{R}^2$ with $0 \le x \le 1$. -/
def strip : Set ℝ² :=
  {x | x 0 ∈ Set.Icc 0 1}

/-- **Glide reflection.** The map $(x, y) \mapsto (1 - x, y + a)$. -/
def glide (a : ℝ) (x : ℝ²) : ℝ² :=
  !₂[1 - x 0, x 1 + a]

/-- **Fundamental domain.** The set of $(x, y)$ with $0 \le x \le 1$ and $0 \le y < a$. -/
def fundDomain (a : ℝ) : Set ℝ² :=
  {x | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Ico 0 a}

/-- **Moebius embedding hypotheses.** The map $f$ satisfies $f(1 - x, y + a) = f(x, y)$ on the
strip $S$, is $C^\infty$ on $S$, its derivative within $S$ is a linear isometry at every point
of $S$, and it is injective on the fundamental domain $[0,1] \times [0,a)$. -/
structure MoebiusHyp (a : ℝ) (f : ℝ² → ℝ³) : Prop where
  periodic : ∀ x ∈ strip, f (glide a x) = f x
  smooth : ContDiffOn ℝ ∞ f strip
  isometry : ∀ x ∈ strip, Isometry (fderivWithin ℝ f strip x)
  injOn : Set.InjOn f (fundDomain a)

/-- **Ruling.** The map $f$ is affine on the segment from $(0, y_0)$ to $(1, y_1)$:
$f((1-t)(0,y_0) + t(1,y_1)) = (1-t) f(0,y_0) + t f(1,y_1)$ for all $t \in [0,1]$. -/
def IsRuling (f : ℝ² → ℝ³) (y₀ y₁ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    f (AffineMap.lineMap !₂[0, y₀] !₂[1, y₁] t) = AffineMap.lineMap (f !₂[0, y₀]) (f !₂[1, y₁]) t

end MathlibExt.Geometry.OptimalMoebius
