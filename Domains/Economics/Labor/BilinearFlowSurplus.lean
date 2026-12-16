/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Bilinear flow surplus with multidimensional skills and job attributes

Lindenlaub and Postel-Vinay's labor market with multidimensional types: a worker has a bundle
$x$ of skills in a box $\prod_k [0, \bar x_k]$, a job has a bundle $y$ of attributes in a box
$\prod_j [\underline y_j, \bar y_j]$ (upper ends may be infinite), and a bilinear technology
gives match output $p(x, y) = (x + a)^\top Q y$ and nonemployment income
$p_0(x) = (x + a)^\top Q b$. `bilinearFlowSurplus` constructs the flow surplus
$\xi(x, y) = (x + a)^\top Q (y - b)$ together with its defining equations on every admissible
match: the double-sum form of $p$, the identity $\xi = p - p_0$, and the derivative
$\sum_k q_{kj} (x_k + a_k)$ of $p$ in the direction of the $j$-th attribute. These three
equations hold for all real data: `matchOutput_eq_sum`, `matchOutput_sub_nonemploymentIncome` and
`fderiv_matchOutput_single` state them for every real matrix and all real vectors.
`HasSingleIndexRepresentation` says when, on admissible matches, a surplus function is a twice
differentiable function of a worker index and a job index that are twice differentiable within
their nonnegative orthants.

## Implementation notes

* The surplus is given by its formula on all of $\mathbb R^X \times \mathbb R^Y$. Match output
  is linear in the job bundle, so its derivative at every job bundle is that linear map, whose
  value at the $j$-th unit vector is the dot product of $x + a$ with the $j$-th column of $Q$.
* `bilinearFlowSurplus` is built from `matchOutput_eq_sum`, `matchOutput_sub_nonemploymentIncome`
  and `fderiv_matchOutput_single`, which hold for all real data. It keeps the model's assumptions
  (positive dimensions, the bounds of the type spaces, a positive shift $a$, and an attribute with
  positive marginal output for every worker) as part of its statement without using them.

## References

* [I. Lindenlaub and F. Postel-Vinay, *Multidimensional sorting under random search*
  (pp. 3505–3506; Assumption 1 and the surplus formula, pp. 3512–3513;
  p. 3524)][lindenlaub2023multidimensional].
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

@[nolint docBlame]
def workerDomain {X : ℕ} (xUpper : Fin X → Option ℝ) : Set (Fin X → ℝ) :=
  Set.pi Set.univ (fun k => boundedBelowInterval 0 (xUpper k))

@[nolint docBlame]
def jobDomain {Y : ℕ} (yLower : Fin Y → ℝ) (yUpper : Fin Y → Option ℝ) :
    Set (Fin Y → ℝ) :=
  Set.pi Set.univ (fun j => boundedBelowInterval (yLower j) (yUpper j))

@[nolint docBlame]
def nonnegativeOrthant (N : ℕ) : Set (Fin N → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ici 0)

/-- **Match output of the bilinear technology.** For a real $X \times Y$ matrix $Q$ and real
vectors $a, x \in \mathbb R^X$ and $y \in \mathbb R^Y$, the match output is $(x + a)^\top Q y$.

Source: [I. Lindenlaub and F. Postel-Vinay, *Multidimensional sorting under random search*
(Assumption 1(a), pp. 3512–3513)][lindenlaub2023multidimensional], stated there for a shift $a$
with positive entries. -/
noncomputable def matchOutput {X Y : ℕ} (Q : Matrix (Fin X) (Fin Y) ℝ)
    (a x : Fin X → ℝ) (y : Fin Y → ℝ) : ℝ :=
  dotProduct (x + a) (Q.mulVec y)

/-- **Nonemployment income of the bilinear technology.** For a real $X \times Y$ matrix $Q$ and
real vectors $a, x \in \mathbb R^X$ and $b \in \mathbb R^Y$, the nonemployment income is
$(x + a)^\top Q b$.

Source: [I. Lindenlaub and F. Postel-Vinay, *Multidimensional sorting under random search*
(Assumption 1(b), p. 3513)][lindenlaub2023multidimensional], stated there for a shift $a$ with
positive entries. -/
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

/-- **Match output of the bilinear technology as a double sum.** For every real $X \times Y$
matrix $Q = (q_{kj})$ and all real vectors $a, x \in \mathbb R^X$ and $y \in \mathbb R^Y$,
$(x + a)^\top Q y = \sum_k \sum_j q_{kj} (x_k + a_k) y_j$.

Source: [I. Lindenlaub and F. Postel-Vinay, *Multidimensional sorting under random search*
(Assumption 1(a), pp. 3512–3513)][lindenlaub2023multidimensional], stated there for a shift $a$
with positive entries. -/
theorem matchOutput_eq_sum {X Y : ℕ} (Q : Matrix (Fin X) (Fin Y) ℝ) (a x : Fin X → ℝ)
    (y : Fin Y → ℝ) :
    matchOutput Q a x y = ∑ k : Fin X, ∑ j : Fin Y, Q k j * (x k + a k) * y j := by
  simp only [matchOutput, dotProduct, Matrix.mulVec, Pi.add_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Bilinear flow surplus as output minus nonemployment income.** For every real $X \times Y$
matrix $Q$ and all real vectors $a, x \in \mathbb R^X$ and $b, y \in \mathbb R^Y$,
$(x + a)^\top Q y - (x + a)^\top Q b = (x + a)^\top Q (y - b)$.

Source: [I. Lindenlaub and F. Postel-Vinay, *Multidimensional sorting under random search*
(the surplus formula after Assumption 1, p. 3513)][lindenlaub2023multidimensional], stated there
for a shift $a$ with positive entries. -/
theorem matchOutput_sub_nonemploymentIncome {X Y : ℕ} (Q : Matrix (Fin X) (Fin Y) ℝ)
    (a : Fin X → ℝ) (b : Fin Y → ℝ) (x : Fin X → ℝ) (y : Fin Y → ℝ) :
    matchOutput Q a x y - nonemploymentIncome Q a b x = dotProduct (x + a) (Q.mulVec (y - b)) := by
  simp only [matchOutput, nonemploymentIncome, Matrix.mulVec_sub, dotProduct_sub]

/-- **Marginal output of an attribute under the bilinear technology.** For every real
$X \times Y$ matrix $Q = (q_{kj})$, all real vectors $a, x \in \mathbb R^X$ and
$y \in \mathbb R^Y$, and every attribute $j$, the derivative of $y \mapsto (x + a)^\top Q y$ at
$y$, applied to the $j$-th unit vector, is $\sum_k q_{kj} (x_k + a_k)$.

Source: [I. Lindenlaub and F. Postel-Vinay, *Multidimensional sorting under random search*
(Assumption 1(c), p. 3513)][lindenlaub2023multidimensional], stated there for a shift $a$ with
positive entries. -/
theorem fderiv_matchOutput_single {X Y : ℕ} (Q : Matrix (Fin X) (Fin Y) ℝ) (a x : Fin X → ℝ)
    (y : Fin Y → ℝ) (j : Fin Y) :
    fderiv ℝ (matchOutput Q a x) y (Pi.single j 1) = ∑ k : Fin X, Q k j * (x k + a k) := by
  -- Match output is linear in the job bundle, so its derivative is the linear map itself.
  let L : (Fin Y → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := matchOutput Q a x
      map_add' := fun u v => by simp [matchOutput, Matrix.mulVec_add, dotProduct_add]
      map_smul' := fun c u => by simp [matchOutput, Matrix.mulVec_smul, dotProduct_smul] }
  have hL : matchOutput Q a x = ⇑(LinearMap.toContinuousLinearMap L) :=
    (LinearMap.coe_toContinuousLinearMap' L).symm
  rw [hL, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap']
  change dotProduct (x + a) (Q.mulVec (Pi.single j 1)) = _
  rw [Matrix.mulVec_single_one]
  simp only [dotProduct, Pi.add_apply, Matrix.col_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

-- The seven hypotheses describe the model's setting and are not used: the defining equations hold
-- for all real data, by `matchOutput_eq_sum`, `matchOutput_sub_nonemploymentIncome` and
-- `fderiv_matchOutput_single`.
set_option linter.unusedVariables false in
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
@[nolint unusedArguments]
noncomputable def bilinearFlowSurplus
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
          ∑ k : Fin X, Q k j * (x k + a k)} :=
  ⟨fun x y => dotProduct (x + a) (Q.mulVec (y - b)), fun x _ y _ =>
    ⟨matchOutput_eq_sum Q a x y, (matchOutput_sub_nonemploymentIncome Q a b x y).symm, rfl,
      fderiv_matchOutput_single Q a x y⟩⟩

end WantedExt.Economics.BilinearFlowSurplusWanted
