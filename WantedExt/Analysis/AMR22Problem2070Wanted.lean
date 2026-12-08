/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# AMR 22, Problem 2070
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.AMR22Problem2070Wanted

/-! Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-022-2070`), CC BY 4.0. -/
open Complex Filter Set
open scoped Topology

/-- The supremum (not necessarily attained) of `‖f z‖` over the closed disc `‖z‖ ≤ r`, taken as a
real `sSup`; it is `sSup`'s junk value when that set is empty or unbounded above. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖f z‖) '' {z : ℂ | ‖z‖ ≤ r})

/-- The growth quotient `log (log (maxModulus f r)) / log r` used to define the order, set to `0`
unless both `r` and `maxModulus f r` exceed `e`. -/
noncomputable def orderGrowth (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  if r > Real.exp 1 ∧ maxModulus f r > Real.exp 1 then
    Real.log (Real.log (maxModulus f r)) / Real.log r
  else 0

/-- The order of `f`: `Filter.limsup` of `fun r => orderGrowth f r` along `atTop`, taken in
`WithTop ℝ`. -/
noncomputable def entireOrder (f : ℂ → ℂ) : WithTop ℝ :=
  Filter.limsup (fun r : ℝ => (orderGrowth f r : WithTop ℝ)) Filter.atTop

/-- The exponent of convergence of the nonzero zeros of `f`: the infimum in `WithTop ℝ` of the
`α > 0` for which `‖z‖ ^ (-α)` is summable over the set of nonzero zeros, or `⊤` when no such
`α` exists. Each zero is counted once, without multiplicity. -/
noncomputable def exponentOfConvergence (f : ℂ → ℂ) : WithTop ℝ :=
  sInf ((fun α : ℝ => (α : WithTop ℝ)) '' {α : ℝ | 0 < α ∧ Summable (fun (z : {z : ℂ // f z = 0
    ∧ z ≠ 0}) => (Real.rpow ‖(z : ℂ)‖ α)⁻¹)})

/-- `f` solves `f'' + H f = 0` on `ℂ`: both `f` and `H` are entire and
`deriv (deriv f) z + H z * f z = 0` for every `z`. -/
def SolvesODE (H f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ Differentiable ℂ H ∧ ∀ z : ℂ, deriv (deriv f) z + H z * f z = 0

/-- `f₁` and `f₂` are each not identically zero and are linearly independent over `ℂ`: the only
coefficients with `c₁ * f₁ z + c₂ * f₂ z = 0` for all `z` are `c₁ = c₂ = 0`. -/
def AreLinearlyIndependent (f₁ f₂ : ℂ → ℂ) : Prop :=
  f₁ ≠ (fun _ => 0) ∧ f₂ ≠ (fun _ => 0) ∧
  ∀ c₁ c₂ : ℂ, (∀ z : ℂ, c₁ * f₁ z + c₂ * f₂ z = 0) → c₁ = 0 ∧ c₂ = 0

/-- The Bank-Laine statement as encoded: for every entire `H` that is not a polynomial function and
whose `entireOrder` is not `⊤` and differs from every natural number, every pair of entire,
linearly independent solutions `f₁`, `f₂` of `f'' + H f = 0` has
`exponentOfConvergence (f₁ * f₂) = ⊤`. -/
def conjecture : Prop :=
  ∀ (H : ℂ → ℂ), Differentiable ℂ H →
    (¬ ∃ p : Polynomial ℂ, ∀ z : ℂ, H z = p.eval z) →
    entireOrder H ≠ ⊤ →
    (∀ n : ℕ, entireOrder H ≠ (↑(n : ℝ) : WithTop ℝ)) →
    ∀ (f₁ f₂ : ℂ → ℂ), Differentiable ℂ f₁ → Differentiable ℂ f₂ →
      SolvesODE H f₁ → SolvesODE H f₂ →
      AreLinearlyIndependent f₁ f₂ →
      exponentOfConvergence (fun z => f₁ z * f₂ z) = ⊤

-- Carried source audit `UM-02302070-Q001` (see the Moved/ record).

/--
Resolved false: Bank-Laine conjecture as formalized (every transcendental entire H of finite
non-integer order and every independent solution pair have lambda(f1 f2)=infinity) is refuted.
Bergweiler-Eremenko (JEMS 2017) give A of order 1+log^2(p/q)/(4 pi^2) (p,q odd; non-integer,
e.g. p=3,q=1 gives ~1.03) with solutions w1, w2 where lambda(w1)=rho(A) and w2 is zero-free, so
lambda(E)=rho(A)<infinity; their 2019 paper extends to every order >1/2. Checked the Lean
encoding: maxModulus/order limsup, exponent of convergence as inf of alpha>0 with summable
|z|^-alpha over zeros (zeros of E are simple, finite exponent gives a non-top value), polynomial
exclusion, order != top and != every natural number. The counterexample satisfies every
hypothesis, so the target is false. This records external mathematics; no external Lean proof
was replayed or imported by this migration. Source: W. Bergweiler, A. Eremenko, On the
Bank-Laine conjecture, J. Eur. Math. Soc. 19 (2017) 1899-1909, https://arxiv.org/abs/1408.2400;
W. Bergweiler, A. Eremenko, Quasiconformal surgery and linear differential equations, J. Anal.
Math. 137 (2019), https://arxiv.org/abs/1510.05731; Hayman-Lingham, Research Problems in
Function Theory, Problem 2.70 and Update 2.70, https://arxiv.org/html/1809.07200. Moved from
`OpenConjectures/Analysis/AMR22Problem2070`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Analysis.AMR22Problem2070Wanted
