/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.SemialgebraicInstance
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-! # NP-hardness of computing exact Lipschitz constants of ReLU networks

Deciding whether a two-layer feedforward ReLU network $f(x) = W_2\,\mathrm{ReLU}(W_1 x)$ has
Euclidean Lipschitz constant at most a given bound is NP-hard, which is why the certified
verification literature settles for tractable upper bounds such as the layerwise spectral-norm
product and LipSDP.

Encoding: an instance is a triple of dimensions, the two weight matrices as lists of rows of
rationals, and the rational bound, decoded from a bitstring with the repository's canonical
`MetaMathlibExt.BitstringEncoding`. Bitstrings that do not decode, and instances whose matrices
do not have the stated shape, are no-instances.

## References

* A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
  efficient estimation*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018),
  3839–3848, Problem 1 (LIP-CST) and Theorem 2.
-/

@[expose] public section

namespace WantedExt.ComputerScience.MachineLearning.LipschitzNPHardWanted

open MetaMathlibExt

/-- An instance of the Lipschitz-constant decision problem: the dimensions $(d_0, d_1, d_2)$, the
weight matrices $W_1$ and $W_2$ as lists of rows of rationals, and the bound $\ell$. -/
abbrev LipInstance : Type := (ℕ × ℕ × ℕ) × List (List ℚ) × List (List ℚ) × ℚ

namespace LipInstance

/-- The dimensions of an instance. -/
def dims (i : LipInstance) : ℕ × ℕ × ℕ := i.1

/-- An instance is well formed when $W_1$ is a $d_1 \times d_0$ matrix of rationals, $W_2$ is a
$d_2 \times d_1$ one, and the bound is nonnegative. -/
def WellFormed (i : LipInstance) : Prop :=
  i.2.1.length = i.1.2.1 ∧ (∀ r ∈ i.2.1, r.length = i.1.1) ∧
    i.2.2.1.length = i.1.2.2 ∧ (∀ r ∈ i.2.2.1, r.length = i.1.2.1) ∧ 0 ≤ i.2.2.2

/-- The entry of a list of rows, read as a real matrix; entries outside the list are `0`. -/
def entry (rows : List (List ℚ)) (a b : ℕ) : ℝ :=
  ((rows.getD a []).getD b 0 : ℚ)

/-- The map of the instance, $f(x) = W_2\,\mathrm{ReLU}(W_1 x)$, on Euclidean space. -/
noncomputable def map (i : LipInstance) (x : EuclideanSpace ℝ (Fin i.1.1)) :
    EuclideanSpace ℝ (Fin i.1.2.2) :=
  (WithLp.equiv 2 _).symm fun k : Fin i.1.2.2 =>
    ∑ j : Fin i.1.2.1, entry i.2.2.1 k j *
      max 0 (∑ n : Fin i.1.1, entry i.2.1 j n * (WithLp.equiv 2 _ x) n)

/-- The yes-instances: the map is Lipschitz with constant at most the bound, in the Euclidean
norm. Since the Lipschitz constant is the supremum of
$\|f(x) - f(y)\|_2 / \|x - y\|_2$, this says exactly $\mathrm{Lip}_2(f) \le \ell$. -/
def Feasible (i : LipInstance) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin i.1.1), ‖i.map x - i.map y‖ ≤ (i.2.2.2 : ℝ) * ‖x - y‖

end LipInstance

open Classical in
/-- **LIP-CST as a decision problem.** It accepts a bitstring exactly when the string decodes,
under the canonical bitstring encoding of instances $((d_0, d_1, d_2), W_1, W_2, \ell)$, to a
well-formed instance whose network $f(x) = W_2\,\mathrm{ReLU}(W_1 x)$ satisfies
$\mathrm{Lip}_2(f) \le \ell$; it rejects every bitstring that does not decode to an instance.

Source: A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
efficient estimation*, NeurIPS 31 (2018), 3839–3848, Problem 1. -/
noncomputable def lipCstDec : ComplexityTheory.DecisionProblem := fun x =>
  match BitstringEncoding.bitDecode (α := LipInstance) x with
  | some i => decide (i.WellFormed ∧ i.Feasible)
  | none => false

/-- **Computing the exact Lipschitz constant of a two-layer ReLU network is NP-hard.** Given
rational matrices $W_1 \in \mathbb Q^{d_1 \times d_0}$ and $W_2 \in \mathbb Q^{d_2 \times d_1}$
and a rational bound $\ell \ge 0$, deciding whether the network
$f(x) = W_2\,\mathrm{ReLU}(W_1 x)$ has Euclidean Lipschitz constant
$$\mathrm{Lip}_2(f) = \sup_{x \ne y} \frac{\|f(x) - f(y)\|_2}{\|x - y\|_2} \le \ell$$
is NP-hard: every decision problem in NP has a polynomial-time many-one reduction
(`Cslib.Complexity.PolyManyOneRed`) to `lipCstDec`. Membership in NP is not claimed, and the
source does not claim it either.

The page states the problem for rational matrices, so that an instance is a finite object; the
source states it for real ones. The decision problem is phrased with the Lipschitz bound
$\|f(x) - f(y)\| \le \ell\,\|x - y\|$ for all $x, y$, which holds exactly when the supremum
defining $\mathrm{Lip}_2(f)$ is at most $\ell$.

Source: A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
efficient estimation*, Advances in Neural Information Processing Systems 31 (NeurIPS 2018),
3839–3848, Problem 1 (LIP-CST) and Theorem 2. -/
public theorem_wanted lipCst_npHard : Cslib.Complexity.NPHard lipCstDec

end WantedExt.ComputerScience.MachineLearning.LipschitzNPHardWanted
