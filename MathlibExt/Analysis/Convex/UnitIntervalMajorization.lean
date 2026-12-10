/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Majorization of non-decreasing functions on the unit interval

For non-decreasing functions `f`, `g` on `[0, 1]`, `f` majorizes `g`, written `g ≺ f`, when
`∫_x^1 g ≤ ∫_x^1 f` for every `x ∈ [0, 1]`, with equality at `x = 0`; `f` weakly majorizes `g`,
written `g ≺_w f`, when only the inequalities hold. For a non-decreasing right-continuous `f`,
the sets `MPS(f)`, `MPS_w(f)` and `MPC(f)` collect the non-decreasing functions that `f`
majorizes, the non-negative ones that `f` weakly majorizes, and those that majorize `f` and take
values between `f(0)` and `f(1)`.

## Main definitions

* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.Majorizes`: majorization, `g ≺ f`.
* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.WeaklyMajorizes`: weak majorization,
  `g ≺_w f`.
* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.meanPreservingSpreads`: `MPS(f)`.
* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.weakMeanPreservingSpreads`: `MPS_w(f)`.
* `MathlibExt.Analysis.Convex.UnitIntervalMajorization.meanPreservingContractions`: `MPC(f)`.

## Implementation notes

The functions are real functions whose values on `[0, 1]` alone matter, non-decreasing on `[0, 1]`
(hence bounded and integrable there) and right-continuous at every point of `[0, 1)`. The source
considers right-continuous functions on `[0, 1]` as elements of `L¹([0, 1])`; here the functions
themselves are the elements, so that functions equal almost everywhere are distinct, and pointwise
conditions are imposed at every point of `[0, 1]`.

## References

* A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic
  applications", Econometrica 89 (2021), 1557–1593.
-/

@[expose] public section

open Set MeasureTheory

namespace MathlibExt.Analysis.Convex.UnitIntervalMajorization

-- A function non-decreasing on `[0, 1]` and right-continuous at every point of `[0, 1)`.
def IsNondecreasingRightContinuous (f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Icc 0 1) ∧ ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt f (Ici x) x

/-- **Majorization of non-decreasing functions on the unit interval.** Let $f$ and $g$ be
non-decreasing functions on $[0, 1]$, right-continuous at every point of $[0, 1)$. Then $f$
*majorizes* $g$, written $g \prec f$, if
$$
\int_x^1 g(s)\, ds \le \int_x^1 f(s)\, ds \quad \text{for all } x \in [0, 1], \qquad
\int_0^1 g(s)\, ds = \int_0^1 f(s)\, ds.
$$

Source: introduced here, for the majorization of A. Kleiner, B. Moldovanu and P. Strack, "Extreme
points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in the
published article as posted by A. Kleiner), Section 1.1, condition (1), which is stated there for
right-continuous non-decreasing functions in $L^1([0, 1])$, whose classes of functions equal almost
everywhere are represented here by their non-decreasing members right-continuous on $[0, 1)$. -/
def Majorizes (f g : ℝ → ℝ) : Prop :=
  IsNondecreasingRightContinuous f ∧ IsNondecreasingRightContinuous g ∧
    (∀ x ∈ Icc (0 : ℝ) 1, ∫ s in x..1, g s ≤ ∫ s in x..1, f s) ∧
    ∫ s in (0 : ℝ)..1, g s = ∫ s in (0 : ℝ)..1, f s

/-- **Weak majorization of non-decreasing functions on the unit interval.** Let $f$ and $g$ be
non-decreasing functions on $[0, 1]$, right-continuous at every point of $[0, 1)$. Then $f$
*weakly majorizes* $g$, written $g \prec_w f$, if
$\int_x^1 g(s)\, ds \le \int_x^1 f(s)\, ds$ for all $x \in [0, 1]$.

Source: introduced here, for the weak majorization of A. Kleiner, B. Moldovanu and P. Strack,
"Extreme points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in
the published article as posted by A. Kleiner), Section 1.1, which is stated there for
right-continuous non-decreasing functions in $L^1([0, 1])$, whose classes of functions equal almost
everywhere are represented here by their non-decreasing members right-continuous on $[0, 1)$. -/
def WeaklyMajorizes (f g : ℝ → ℝ) : Prop :=
  IsNondecreasingRightContinuous f ∧ IsNondecreasingRightContinuous g ∧
    ∀ x ∈ Icc (0 : ℝ) 1, ∫ s in x..1, g s ≤ ∫ s in x..1, f s

/-- **The mean-preserving spreads of a non-decreasing function.** For a non-decreasing function
$f$ on $[0, 1]$, right-continuous at every point of $[0, 1)$, $\mathrm{MPS}(f)$ is the set of the
functions $g$ on $[0, 1]$, non-decreasing and right-continuous at every point of $[0, 1)$, with
$g \prec f$.

Source: introduced here, for the set $\mathrm{MPS}(f)$ of A. Kleiner, B. Moldovanu and P. Strack,
"Extreme points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in
the published article as posted by A. Kleiner), Section 2, which is stated there for
right-continuous non-decreasing functions in $L^1([0, 1])$, whose classes of functions equal almost
everywhere are represented here by their non-decreasing members right-continuous on $[0, 1)$. -/
def meanPreservingSpreads (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {g | Majorizes f g}

/-- **The weak mean-preserving spreads of a non-decreasing function.** For a non-decreasing
function $f$ on $[0, 1]$, right-continuous at every point of $[0, 1)$, $\mathrm{MPS}_w(f)$ is the
set of the non-negative functions $g$ on $[0, 1]$, non-decreasing and right-continuous at every
point of $[0, 1)$, with $g \prec_w f$.

Source: introduced here, for the set $\mathrm{MPS}_w(f)$ of A. Kleiner, B. Moldovanu and P. Strack,
"Extreme points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in
the published article as posted by A. Kleiner), Section 2, which is stated there for
right-continuous non-decreasing functions in $L^1([0, 1])$, whose classes of functions equal almost
everywhere are represented here by their non-decreasing members right-continuous on $[0, 1)$. -/
def weakMeanPreservingSpreads (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {g | WeaklyMajorizes f g ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x}

/-- **The mean-preserving contractions of a non-decreasing function.** For a non-decreasing
function $f$ on $[0, 1]$, right-continuous at every point of $[0, 1)$, $\mathrm{MPC}(f)$ is the
set of the functions $g$ on $[0, 1]$, non-decreasing and right-continuous at every point of
$[0, 1)$, with $f \prec g$ and $f(0) \le g(x) \le f(1)$ for every $x \in [0, 1]$.

Source: introduced here, for the set $\mathrm{MPC}(f)$ of A. Kleiner, B. Moldovanu and P. Strack,
"Extreme points and majorization: economic applications", Econometrica 89 (2021), 1557–1593 (read in
the published article as posted by A. Kleiner), Section 2, which is stated there for
right-continuous non-decreasing functions in $L^1([0, 1])$, whose classes of functions equal almost
everywhere are represented here by their non-decreasing members right-continuous on $[0, 1)$. -/
def meanPreservingContractions (f : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {g | Majorizes g f ∧ ∀ x ∈ Icc (0 : ℝ) 1, f 0 ≤ g x ∧ g x ≤ f 1}

-- Majorization is reflexive on the non-decreasing right-continuous functions.
theorem majorizes_refl {f : ℝ → ℝ} (hf : IsNondecreasingRightContinuous f) : Majorizes f f :=
  ⟨hf, hf, fun _ _ => le_rfl, rfl⟩

-- Majorization implies weak majorization.
theorem Majorizes.weaklyMajorizes {f g : ℝ → ℝ} (h : Majorizes f g) : WeaklyMajorizes f g :=
  ⟨h.1, h.2.1, h.2.2.1⟩

end MathlibExt.Analysis.Convex.UnitIntervalMajorization
