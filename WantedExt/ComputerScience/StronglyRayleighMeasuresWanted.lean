/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Algebra.MvPolynomial.Stable
public import MathlibExt.Probability.PointProcess.BinaryCylinderLaw

@[expose] public section

namespace BinaryCylinderLaw

open MeasureTheory
open scoped BigOperators

/-- The count $|S \cap A|$, where the configuration `x` encodes
$S = \{i : x_i = \mathrm{true}\}$. -/
def subsetCount {m : ℕ} (A : Finset (Fin m)) (x : Fin m → Bool) : ℕ :=
  (A.filter fun i ↦ x i = true).card

/-- For pairwise disjoint blocks $A_1, \ldots, A_n$, the aggregate count
$A_I = \sum_{i \in I} |S \cap A_i|$. The formula also defines a count sum for arbitrary blocks. -/
def aggregateCount {m n : ℕ} (A : Fin n → Finset (Fin m))
    (I : Finset (Fin n)) (x : Fin m → Bool) : ℕ :=
  ∑ i ∈ I, subsetCount (A i) x

/-- A probability law on subsets of $[m]$ is $k$-homogeneous if it is supported on
$k$-element sets. Configurations encode subsets by their occupied sites. -/
def IsHomogeneous {m : ℕ} (μ : BinaryCylinderLaw (Fin m)) (k : ℕ) : Prop :=
  ∀ x : Fin m → Bool,
    (μ : Measure (Fin m → Bool)) {x} ≠ 0 → subsetCount Finset.univ x = k

/-- **Strongly Rayleigh probability measures on subsets of a finite ground set.**
The probability laws on $2^{[m]}$ are represented by `BinaryCylinderLaw (Fin m)`:
a configuration `x` represents the subset $S = \{i : x_i = \mathrm{true}\}$.
Their existing generating polynomial is
$g_μ(z) = \sum_{S \subseteq [m]} μ(S) \prod_{i \in S} z_i$, with nonnegative real
atom masses embedded in $\mathbb{C}$. The Strongly Rayleigh laws are exactly those
for which this polynomial is real stable, equivalently $g_μ(z) \ne 0$ whenever
$\operatorname{Im}(z_i) > 0$ for every $i$.

Independently, `IsHomogeneous μ k` means support on $k$-element subsets. For
pairwise disjoint blocks $A_1, \ldots, A_n$ and a configuration sampled from $μ$,
`subsetCount (A i)` is $|S \cap A_i|$ and `aggregateCount A I` is their sum over $i \in I$.

Source: Julius Borcea, Petter Brändén, and Thomas M. Liggett,
*Negative Dependence and the Geometry of Polynomials*, Journal of the American
Mathematical Society (2009), arXiv:0707.2340. -/
def_wanted stronglyRayleighMeasures (m : ℕ) :
    {P : Set (BinaryCylinderLaw (Fin m)) //
      ∀ μ : BinaryCylinderLaw (Fin m), μ ∈ P ↔ μ.StronglyRayleighFinite}

end BinaryCylinderLaw
