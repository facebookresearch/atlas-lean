/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
AMR-022-2018 (Problem 2.18): Equality in Hadamard convexity.
With b(r) = (d/d log r)² log M(r,f) ≥ 0, can b(r+0) = b(r-0) = 0 for an
entire function? Here b(r±0) are the one-sided limits of the
second-derivative function b at the radius r, taken where the
derivatives genuinely exist. Resolved affirmatively by London, who
constructed f(z) = (1-z)e^{αz+βz²+γz³} with b(2+0) = b(2-0) = 0.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import MathlibExt.Analysis.Complex.Wiman
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.HadamardConvexityEqualityWanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-2018`), CC BY 4.0 (Problem 2.18). -/

/-- Log maximum modulus L(s) = log M(e^s, f). -/
noncomputable def logMaxModulus (f : ℂ → ℂ) (s : ℝ) : ℝ :=
  Real.log (Complex.wimanMaximumModulus f (Real.exp s))

/-- b(r) = (d/d log r)² log M(r,f): the second derivative of
`logMaxModulus f` at `log r`. -/
noncomputable def hadamardB (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  deriv (deriv (logMaxModulus f)) (Real.log r)

/-- The first and second derivatives genuinely exist on a punctured
right neighborhood of `log r` (excluding totalized junk zeros). -/
def EventuallyDifferentiableRight (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ᶠ s in nhdsWithin (Real.log r) (Set.Ioi (Real.log r)),
    DifferentiableAt ℝ (logMaxModulus f) s ∧
      DifferentiableAt ℝ (deriv (logMaxModulus f)) s

/-- The first and second derivatives genuinely exist on a punctured
left neighborhood of `log r`. -/
def EventuallyDifferentiableLeft (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ᶠ s in nhdsWithin (Real.log r) (Set.Iio (Real.log r)),
    DifferentiableAt ℝ (logMaxModulus f) s ∧
      DifferentiableAt ℝ (deriv (logMaxModulus f)) s

/-- b(r+0) = 0: the second-derivative function tends to 0 as the
radius approaches r from the right. -/
def rightLimitZero (f : ℂ → ℂ) (r : ℝ) : Prop :=
  Filter.Tendsto (hadamardB f)
    (nhdsWithin r (Set.Ioi r)) (nhds 0)

/-- b(r-0) = 0: the second-derivative function tends to 0 as the
radius approaches r from the left. -/
def leftLimitZero (f : ℂ → ℂ) (r : ℝ) : Prop :=
  Filter.Tendsto (hadamardB f)
    (nhdsWithin r (Set.Iio r)) (nhds 0)

/-- [AMR-022-2018] Some transcendental entire function attains two-sided
zero slope: both one-sided limits of b exist and equal 0, with genuine
differentiability on both punctured sides. -/
def conjecture : Prop :=
  ∃ f : ℂ → ℂ, ∃ r : ℝ, 0 < r ∧ Differentiable ℂ f ∧
    Complex.IsTranscendental f ∧
    EventuallyDifferentiableRight f r ∧ EventuallyDifferentiableLeft f r ∧
    rightLimitZero f r ∧ leftLimitZero f r

/--
Resolved true: The problem book's Update 2.18 says London gave a positive answer by constructing
f(z)=(1-z)exp(alpha z+beta z^2+gamma z^3) with b(2+0)=b(2-0)=0, where b(r)=(d/dlog r)^2 log
M(r,f). This f is entire, and it is transcendental for the nonzero exponent the construction
needs (the exponent-free case 1-z has b>0). Problem 2.18 states that log M(r) is analytic in r
except at isolated points. That gives the Lean target's punctured one-sided
twice-differentiability, so the target's one-sided Tendsto to 0 at r=2 is witnessed. The primary
paper is paywalled and was not read. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: Hayman and Lingham, Research Problems in
Function Theory, arXiv:1809.07200, Problem 2.18 and Update 2.18,
https://arxiv.org/html/1809.07200; R. R. London, A note on Hadamard's three circles theorem,
Bull. London Math. Soc. 9 (1977), no. 2, 182-185, https://doi.org/10.1112/blms/9.2.182. Moved
from `OpenConjectures/Analysis/HadamardConvexityEquality`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Analysis.HadamardConvexityEqualityWanted
