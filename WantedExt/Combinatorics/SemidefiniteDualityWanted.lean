/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.CompleteLattice.Basic
import MathlibExt.Analysis.Convex.ConicDuality
import MathlibExt.Analysis.Convex.FirstOrderCondition
import MathlibExt.Analysis.Convex.FinsetSum
import MathlibExt.Analysis.Convex.LagrangeDuality

@[expose] public section

namespace MathlibExt.Combinatorics.SemidefiniteDualityWanted

open Matrix

/-- **Semidefinite programming duality under Slater's condition.** Let C, A₁, …, Aₘ
be real symmetric n × n matrices (n ≥ 1) and b ∈ ℝᵐ. For the primal program
p⋆ = sup{tr(CX) : tr(AᵢX) = bᵢ, X ⪰ 0} and the dual program
d⋆ = inf{bᵀy : S(y) := Σᵢ yᵢAᵢ − C ⪰ 0}: weak duality holds pointwise, with the gap
bᵀy − tr(CX) equal to tr(S(y)X) ≥ 0, hence p⋆ ≤ d⋆ unconditionally in EReal
(the EReal sSup of the primal values is at most the EReal sInf of the dual values,
covering infeasible and unbounded programs); if p⋆ is finite with real least upper bound p
and a strictly feasible X₀ ≻ 0 exists then p is the least dual value (IsLeast), i.e. p⋆ = d⋆
with the dual infimum attained, and dually if d⋆ is finite with real greatest lower bound d
and some y₀ has S(y₀) ≻ 0 then d is the greatest primal value (IsGreatest), i.e. p⋆ = d⋆
with the primal supremum attained; feasible X, (y, S) have tr(CX) = bᵀy iff tr(SX) = 0, iff
XS = 0.

Sources: L. Vandenberghe and S. Boyd, "Semidefinite programming", SIAM Review 38(1)
(1996), 49–95 (§3.1), https://doi.org/10.1137/1038003; S. Boyd and L. Vandenberghe,
Convex Optimization, Cambridge University Press, 2004, §5.9,
https://web.stanford.edu/~boyd/cvxbook/; B. Gärtner and J. Matoušek, Approximation
Algorithms and Semidefinite Programming, Springer, 2012, Ch. 4 (§4.2),
https://doi.org/10.1007/978-3-642-22015-9. -/
public theorem_wanted semidefinite_weak_and_strong_duality
    (n m : ℕ) (hn : 1 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℝ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin m → ℝ) (hC : C.IsSymm) (hA : ∀ i, (A i).IsSymm) :
    let slack : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun y => (∑ i, y i • A i) - C
    let primal : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {X | X.PosSemidef ∧ ∀ i, ((A i * X).trace) = b i}
    let dual : Set (Fin m → ℝ) := {y | (slack y).PosSemidef}
    let primalObj : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X => (C * X).trace
    let dualObj : (Fin m → ℝ) → ℝ := fun y => ∑ i, b i * y i
    (∀ X ∈ primal, ∀ y ∈ dual,
      dualObj y - primalObj X = ((slack y * X).trace) ∧ 0 ≤ ((slack y * X).trace)) ∧
    (sSup (((↑) : ℝ → EReal) '' (primalObj '' primal)) ≤ sInf (((↑) : ℝ →
      EReal) '' (dualObj '' dual))) ∧
    (∀ p : ℝ, IsLUB (primalObj '' primal) p →
      (∃ X₀, X₀.PosDef ∧ ∀ i, ((A i * X₀).trace) = b i) →
      IsLeast (dualObj '' dual) p) ∧
    (∀ d : ℝ, IsGLB (dualObj '' dual) d →
      (∃ y₀, (slack y₀).PosDef) →
      IsGreatest (primalObj '' primal) d) ∧
    (∀ X ∈ primal, ∀ y ∈ dual,
      (primalObj X = dualObj y ↔ ((slack y * X).trace) = 0) ∧
      (((slack y * X).trace) = 0 ↔ X * slack y = 0))

end MathlibExt.Combinatorics.SemidefiniteDualityWanted
