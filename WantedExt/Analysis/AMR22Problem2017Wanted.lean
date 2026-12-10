/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AMR 22, Problem 2017
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import MathlibExt.Analysis.Complex.Wiman
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem2017Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-2017`, dataset id 2302017), CC BY 4.0, from ulamai/UnsolvedMath:
"If f is a non-constant entire function and b(r) = (r d/dr)² log M(r,f), then
limsup_{r→∞} b(r) ≥ A with 0.18 < A ≤ 1/4 (Hayman). What is the best value of A?
It seems fair to conjecture the correct constant is 1/4." The source update excludes
monomials and reports that Kjellberg disproved the `1/4` conjecture. -/

/-- Maximum modulus function `M(r, f)`: supremum of `‖f z‖` over `‖z‖ ≤ r`. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ z : ℂ, ‖z‖ ≤ r ∧ y = ‖f z‖ }

/-- Log maximum modulus `log M(r, f)`. -/
noncomputable def logMaxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  Real.log (maxModulus f r)

/-- First-order operator `r d/dr` applied to `g` at `r`, with Mathlib's total `deriv`: the
derivative is taken to be `0` at a radius where `g` is not differentiable. -/
noncomputable def theta (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * deriv g r

/-- Hayman function `b(r) = (r d/dr)^2 log M(r, f)`. Both derivatives are total (see `theta`): at a
radius where the function being differentiated has no derivative, its derivative is taken to be
`0`, so `b(r)` is defined for every real `r`. Wherever `log M(·, f)` is twice differentiable on a
neighbourhood of `r`, `b(r)` is the classical value; at the other radii it is the value this
convention produces, and those radii are not excluded from `haymanLimsup`. -/
noncomputable def haymanB (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  theta (fun s => theta (logMaxModulus f) s) r

/-- The extended-real limsup of `b(r)`, which records `+∞` for an unbounded-above
Hayman function. -/
noncomputable def haymanLimsup (f : ℂ → ℂ) : EReal :=
  Filter.limsup (fun r : ℝ => (haymanB f r : EReal)) Filter.atTop

/-- **Hayman's lower bound for the limsup of b(r).**
There is an absolute constant $A$ with $0.18 < A \le 1/4$ such that
$\limsup_{r\to\infty} b(r) \ge A$ for every transcendental entire function $f$, where
$b(r) = (r\,d/dr)^2 \log M(r, f)$, $M(r, f)$ is the maximum modulus of $f$ on $|z| \le r$, and the
limsup is taken in the extended reals. At a radius where a derivative in $b(r)$ does not exist, this
statement takes that derivative to be $0$; the convention is this statement's, not the source's, for
which $b(r)$ exists except at isolated points where its one-sided limits may differ. The source
states the bound for non-constant entire functions, with the monomials excluded; this statement
restricts it to transcendental entire functions.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 29. Problem 2.17: "If $f(z)$ is a non-constant
entire function and $b(r) = \left(r\frac{d}{dr}\right)^2 \log M(r, f)$, then
$\limsup_{r\to\infty} b(r) \ge A$ (2.4) where $A$ is an absolute constant, such that
$0.18 < A \le \frac14$, see Hayman [399]." Update 2.17: "In this problem, and also in Problem 2.18,
the monomials $az^n$ should be excluded." Problem 2.18: "Since $\log M(r, f)$ is an analytic
function of $r$, except for isolated points, $b(r)$ exists except at isolated points where the right
and left limits $b(r \mp 0)$ still exist, but may be different."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 2.17, Update 2.17 and Problem 2.18, p. 29.
-/
def haymanBound : Prop :=
  ∃ A : ℝ, 0.18 < A ∧ A ≤ 1 / 4 ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Complex.IsTranscendental f →
      haymanLimsup f ≥ (A : EReal)

/-- The lower bound with the conjectured constant `1 / 4`: every transcendental entire `f` has
`limsup b(r) ≥ 1 / 4`, the limsup taken in the extended reals. It does not assert that `1 / 4`
cannot be replaced by a larger constant (the historical claim that `1 / 4` is the best constant).
The source's Update 2.17 records that Kjellberg disproved this lower bound. -/
def conjecture : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Complex.IsTranscendental f →
    haymanLimsup f ≥ ((1 / 4 : ℝ) : EReal)

-- Carried source audit `AMR-022-2017` (see the Moved/ record).

/--
**Negation of the conjectured lower bound $1/4$ for the limsup of $b(r)$, as a statement.**
This is the statement that some transcendental entire function $f$ has
$\limsup_{r\to\infty} b(r) < 1/4$, with $b(r) = (r\,d/dr)^2 \log M(r, f)$, $M(r, f)$ the maximum
modulus of $f$ on $|z| \le r$, the limsup taken in the extended reals, and a derivative that does
not exist taken to be $0$, as in Hayman's bound above. The source states the problem for "a
non-constant entire function", with "the monomials $az^n$" excluded (Problem 2.17 and Update 2.17);
the class of transcendental entire functions and the convention at radii where a derivative does not
exist are this statement's.

Source claims: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth
Anniversary Edition (2019), arXiv:1809.07200v2, p. 29. Problem 2.17: "If $f(z)$ is a non-constant
entire function and $b(r) = \left(r\frac{d}{dr}\right)^2 \log M(r, f)$, then
$\limsup_{r\to\infty} b(r) \ge A$ (2.4) where $A$ is an absolute constant, such that
$0.18 < A \le \frac14$, see Hayman [399]. What is the best value of $A$? It seems fair to conjecture
that the correct constant in (2.4) is in fact $\frac14$." Update 2.17: "Kjellberg [476] proved that
this conjecture is false, and that $0.24 < A < 0.248$. In this problem, and also in Problem 2.18,
the monomials $az^n$ should be excluded."

Source: W. K. Hayman and E. F. Lingham, *Research Problems in Function Theory*, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200v2, Problem 2.17 and Update 2.17, p. 29.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.AMR22Problem2017Wanted
