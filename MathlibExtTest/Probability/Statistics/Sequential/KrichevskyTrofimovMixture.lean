/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.KrichevskyTrofimovMixture

/-!
# Tests for the arcsine-mixture form of the Krichevsky–Trofimov mass

The case $s = f = 0$ says that the arcsine density, the density of $\mathrm{Beta}(1/2, 1/2)$,
integrates to $1$ on $[0, 1]$; the case $s = 1$, $f = 0$ gives its mean $1/2$; the case
$s = f = 1$ gives $\int_0^1 u (1 - u) / (\pi \sqrt{u (1 - u)}) \, du = 1/8$.
-/

@[expose] public section

open MathlibExt.Probability.Statistics

/-- The arcsine density integrates to one: the case $s = f = 0$. -/
example :
    ∫ u in (0 : ℝ)..1, u ^ 0 * (1 - u) ^ 0 / (Real.pi * Real.sqrt (u * (1 - u))) = 1 := by
  rw [← ktMass_eq_integral, ktMass_zero_zero]

/-- The arcsine law has mean $1/2$: the case $s = 1$, $f = 0$. -/
example :
    ∫ u in (0 : ℝ)..1, u ^ 1 * (1 - u) ^ 0 / (Real.pi * Real.sqrt (u * (1 - u))) = 1 / 2 := by
  rw [← ktMass_eq_integral]
  norm_num [ktMass]

/-- The case $s = f = 1$: the mixture probability of the sequences $10$ and $01$ is $1/8$. -/
example :
    ∫ u in (0 : ℝ)..1, u ^ 1 * (1 - u) ^ 1 / (Real.pi * Real.sqrt (u * (1 - u))) = 1 / 8 := by
  rw [← ktMass_eq_integral]
  norm_num [ktMass, Nat.factorial]

#print axioms MathlibExt.Probability.Statistics.ktMass_eq_integral
