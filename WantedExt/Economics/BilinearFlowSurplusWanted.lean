/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic

/-!
# Bilinear flow surplus with multidimensional skills and job attributes
-/

@[expose] public section

namespace WantedExt.Economics.BilinearFlowSurplusWanted

open scoped BigOperators

/-- For a real lower endpoint `l`, the interval is `[l,u]` when the upper endpoint is `some u`, and
`[l,∞)` when it is `none`. -/
def boundedBelowInterval (lower : ℝ) (upper : Option ℝ) : Set ℝ :=
  match upper with
  | none => Set.Ici lower
  | some u => Set.Icc lower u

def workerDomain {X : ℕ} (xUpper : Fin X → Option ℝ) : Set (Fin X → ℝ) :=
  Set.pi Set.univ (fun k => boundedBelowInterval 0 (xUpper k))

def jobDomain {Y : ℕ} (yLower : Fin Y → ℝ) (yUpper : Fin Y → Option ℝ) :
    Set (Fin Y → ℝ) :=
  Set.pi Set.univ (fun j => boundedBelowInterval (yLower j) (yUpper j))

def nonnegativeOrthant (N : ℕ) : Set (Fin N → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ici 0)

noncomputable def matchOutput {X Y : ℕ} (Q : Matrix (Fin X) (Fin Y) ℝ)
    (a x : Fin X → ℝ) (y : Fin Y → ℝ) : ℝ :=
  dotProduct (x + a) (Q.mulVec y)

noncomputable def nonemploymentIncome {X Y : ℕ} (Q : Matrix (Fin X) (Fin Y) ℝ)
    (a : Fin X → ℝ) (b : Fin Y → ℝ) (x : Fin X → ℝ) : ℝ :=
  dotProduct (x + a) (Q.mulVec b)

/-- Twice differentiability relative to the entire nonnegative orthant, including its boundary.
The ambient function's values outside the orthant are unrestricted. -/
def twiceDifferentiableOnOrthant (N : ℕ) (f : (Fin N → ℝ) → ℝ) : Prop :=
  DifferentiableOn ℝ f (nonnegativeOrthant N) ∧
    DifferentiableOn ℝ (fderivWithin ℝ f (nonnegativeOrthant N)) (nonnegativeOrthant N)

/-- For the given surplus `ξ`, there exist real-valued worker and job indices `I` and `J`, twice
differentiable within their respective closed nonnegative orthants, and an aggregator
`g : ℝ × ℝ → ℝ`, twice differentiable on the whole plane, such that `ξ x y = g (I x, J y)` for every
admissible worker `x` and job `y`. Lindenlaub and Postel-Vinay (2023, p. 3524) instead take
nonnegative index values and define the aggregator on the nonnegative quadrant.

Source: I. Lindenlaub and F. Postel-Vinay, "Multidimensional sorting under random search",
Journal of Political Economy 131(12):3497–3539 (2023), https://doi.org/10.1086/725362,
p. 3524 (single-index representation). -/
def HasSingleIndexRepresentation {X Y : ℕ} (xUpper : Fin X → Option ℝ)
    (yLower : Fin Y → ℝ) (yUpper : Fin Y → Option ℝ)
    (ξ : (Fin X → ℝ) → (Fin Y → ℝ) → ℝ) : Prop :=
  ∃ (I : (Fin X → ℝ) → ℝ) (J : (Fin Y → ℝ) → ℝ) (ξtilde : ℝ × ℝ → ℝ),
    twiceDifferentiableOnOrthant X I ∧ twiceDifferentiableOnOrthant Y J ∧
    Differentiable ℝ ξtilde ∧ Differentiable ℝ (fderiv ℝ ξtilde) ∧
    ∀ x ∈ workerDomain xUpper, ∀ y ∈ jobDomain yLower yUpper,
      ξ x y = ξtilde (I x, J y)

/-- **Bilinear flow surplus with multidimensional skills and job attributes.**
There are finitely many skills and attributes, both dimensions positive. Worker skills lie
in `[0, xUpper k]`, with strictly positive finite upper bounds or no upper bound. Job
attributes lie in `[yLower j, yUpper j]`, with nonnegative lower bounds and strictly larger
finite upper bounds or no upper bound. The matrix `Q` and vector `b` are arbitrary real
parameters, and every component of the shift `a` is strictly positive. One fixed attribute
has positive marginal output for every admissible worker bundle.

The object is a surplus function with its defining equations on every admissible match: match output
is `(x + a)ᵀ Q y`, equal to `∑ k, ∑ j, Q k j * (x k + a k) * y j`; nonemployment income is
`(x + a)ᵀ Q b`; and surplus is their difference, `(x + a)ᵀ Q (y - b)`. For every admissible match
and each `j`, the derivative of match output in the job direction `eⱼ` is
`∑ k, Q k j * (x k + a k)`. Its values outside the matching domain are unrestricted.

Source: I. Lindenlaub and F. Postel-Vinay, "Multidimensional sorting under random search",
Journal of Political Economy 131(12):3497–3539 (2023), https://doi.org/10.1086/725362:
p. 3506 (output and nonemployment income), Assumption 1(a)–(c) and the following surplus
formula, pp. 3511–3513. -/
def_wanted bilinearFlowSurplus
    (X Y : ℕ) (hX : 1 ≤ X) (hY : 1 ≤ Y)
    (xUpper : Fin X → Option ℝ) (yLower : Fin Y → ℝ) (yUpper : Fin Y → Option ℝ)
    (hxUpper : ∀ k u, xUpper k = some u → 0 < u)
    (hyLower : ∀ j, 0 ≤ yLower j)
    (hyUpper : ∀ j u, yUpper j = some u → yLower j < u)
    (Q : Matrix (Fin X) (Fin Y) ℝ) (a : Fin X → ℝ) (b : Fin Y → ℝ)
    (ha : ∀ k, 0 < a k)
    (hpositiveMarginal : ∃ j : Fin Y, ∀ x ∈ workerDomain xUpper,
      0 < ∑ k : Fin X, Q k j * (x k + a k)) :
    {ξ : (Fin X → ℝ) → (Fin Y → ℝ) → ℝ //
      ∀ x ∈ workerDomain xUpper, ∀ y ∈ jobDomain yLower yUpper,
        matchOutput Q a x y = ∑ k : Fin X, ∑ j : Fin Y, Q k j * (x k + a k) * y j ∧
        ξ x y = matchOutput Q a x y - nonemploymentIncome Q a b x ∧
        ξ x y = dotProduct (x + a) (Q.mulVec (y - b)) ∧
        ∀ j : Fin Y, fderiv ℝ (matchOutput Q a x) y (Pi.single j 1) =
          ∑ k : Fin X, Q k j * (x k + a k)}

end WantedExt.Economics.BilinearFlowSurplusWanted
