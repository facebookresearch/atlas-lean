/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Data.Tree.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Branch decomposition of a reconstructed birth–death tree -/

@[expose] public section

namespace WantedExt.Biology.BranchDecompositionWanted

open MeasureTheory Filter
open scoped Topology
open MathlibExt.Probability.LinearBirthDeath

/-- Admissible tree shapes: a leaf holds at any age `t` with `0 ≤ t`; a node at age `x`
with daughters `l` and `r` holds when `0 < x`, `x < t`, and both daughters are
admissible at `x`. Internal edges thus have positive length, and both daughters begin
at their parent's age. -/
def Admissible : ℝ → BinaryTree ℝ → Prop
  | t, .nil => 0 ≤ t
  | t, .node x l r => 0 < x ∧ x < t ∧ Admissible x l ∧ Admissible x r

/-- Internal edges as `(endpoint age, length)` pairs in preorder: `[]` for a leaf, else
`(x, t - x)` followed by both daughters' edges at age `x`. Includes the stem. -/
def internalBranches : ℝ → BinaryTree ℝ → List (ℝ × ℝ)
  | _, .nil => []
  | t, .node x l r => (x, t - x) :: (internalBranches x l ++ internalBranches x r)

/-- Pendant lengths: `[t]` for a single tip, else both daughters' pendant lengths at age
`x`. Each entry is the age of its parent bifurcation (or the stem age for one tip). -/
def pendantBranches : ℝ → BinaryTree ℝ → List ℝ
  | t, .nil => [t]
  | _, .node x l r => pendantBranches x l ++ pendantBranches x r

/-- `noEvent b d z = exp (-(b + d) * z)`: probability of no birth or death over length
`z`, for `b, d ≥ 0` and `z ≥ 0`. -/
noncomputable def noEvent (b d z : ℝ) : ℝ := Real.exp (-(b + d) * z)

/-- `hiddenBirthTerm b d x 0 z = noEvent b d z`. For `n + 1`, integrate over the first
birth at elapsed time `s ∈ [0, z]` with density `2 * b * noEvent b d s *
extinctionProb b d (x + z - s)`: either daughter may be retained while the other has no
descendants after `x + z - s`. The remaining `n` births run over `z - s`. Uses `b > 0`,
`d ≥ 0` and `x, z ≥ 0`. -/
noncomputable def hiddenBirthTerm (b d x : ℝ) : ℕ → ℝ → ℝ
  | 0, z => noEvent b d z
  | n + 1, z => ∫ s in Set.Icc 0 z,
      2 * b * noEvent b d s * extinctionProb b d (x + z - s) *
        hiddenBirthTerm b d x n (z - s)

/-- Depth-`n` first-event density, by cases. `truncatedDensity b d 0 t T = 0`. On a leaf,
`truncatedDensity b d (n+1) t .nil = noEvent b d t + ∫ s in [0, t],
2 * b * noEvent b d s * extinctionProb b d (t - s) *
truncatedDensity b d n (t - s) .nil`. On `.node x l r`,
`truncatedDensity b d (n+1) t (.node x l r)` equals
`b * noEvent b d (t - x) * truncatedDensity b d n x l * truncatedDensity b d n x r +
∫ s in [0, t - x], 2 * b * noEvent b d s * extinctionProb b d (t - s) *
truncatedDensity b d n (t - s) (.node x l r)`, with both daughters' densities at depth `n`.
Density is with respect to Lebesgue measure on visible bifurcation ages for a fixed
planar topology. -/
noncomputable def truncatedDensity (b d : ℝ) : ℕ → ℝ → BinaryTree ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, t, .nil => noEvent b d t +
      ∫ s in Set.Icc 0 t, 2 * b * noEvent b d s * extinctionProb b d (t - s) *
        truncatedDensity b d n (t - s) .nil
  | n + 1, t, .node x l r =>
      b * noEvent b d (t - x) * truncatedDensity b d n x l *
          truncatedDensity b d n x r +
        ∫ s in Set.Icc 0 (t - x),
          2 * b * noEvent b d s * extinctionProb b d (t - s) *
            truncatedDensity b d n (t - s) (.node x l r)

/-- `treeDensity b d t T = limUnder atTop (fun n => truncatedDensity b d n t T)`: the
first-event density after removing the truncation. Outside the admissible parameter domain
this is the totalized `limUnder`; convergence on that domain is part of the result. -/
noncomputable def treeDensity (b d t : ℝ) (T : BinaryTree ℝ) : ℝ :=
  limUnder atTop (fun n => truncatedDensity b d n t T)

/-- `reconstructedLikelihood b d t T = (numLeaves - 1)! * treeDensity b d t T`: the
source's likelihood convention of Eq. (19), multiplying the planar first-event density by
`(number of tips - 1)!`. This fixes the reference-density normalization; it does not
condition on a fixed tip count or on survival. The stem is included. -/
noncomputable def reconstructedLikelihood (b d t : ℝ) (T : BinaryTree ℝ) : ℝ :=
  ((T.numLeaves - 1).factorial : ℝ) * treeDensity b d t T

/-- Closed form for the internal branch factor `G_{x,t}(z)` of Eq. (25):
`((b - d * exp ((d - b) * x)) / (b - d * exp ((d - b) * (z + x))))^2 * exp ((d - b) * z)`,
for `b > 0`, `d ≥ 0`, `b ≠ d`. The age `t` only restricts the domain to `0 ≤ x`, `0 ≤ z`,
`x + z ≤ t`. Real division is totalized outside the unequal-rate nonnegative-time domain. -/
noncomputable def internalFactor (b d x z : ℝ) : ℝ :=
  ((b - d * Real.exp ((d - b) * x)) /
    (b - d * Real.exp ((d - b) * (z + x)))) ^ 2 * Real.exp ((d - b) * z)

/-- Closed form for the pendant factor `D_t^{(1)}(z)` of Eq. (26):
`(((b - d) * exp (d * z)) / (b - d * exp ((d - b) * z)))^2 * exp (-(b + d) * z)`,
on `0 ≤ z ≤ t`. -/
noncomputable def pendantFactor (b d z : ℝ) : ℝ :=
  (((b - d) * Real.exp (d * z)) /
    (b - d * Real.exp ((d - b) * z))) ^ 2 * Real.exp (-(b + d) * z)

/-- `threeTipLikelihood b d x₁ x₂ = 2 * treeDensity b d x₂ .nil * treeDensity b d x₂
(.node x₁ .nil .nil)`: the root splits at age `x₂`, and one daughter splits at age `x₁`.
The factor `2` counts the two choices of which daughter splits. There is no incoming root
edge or root speciation factor. -/
noncomputable def threeTipLikelihood (b d x₁ x₂ : ℝ) : ℝ :=
  2 * treeDensity b d x₂ .nil * treeDensity b d x₂ (.node x₁ .nil .nil)

/-- Explicit three-tip closed form of Nee, May and Harvey (1994b), Eq. (20), with the
root at age `x₂` and the remaining bifurcation at age `x₁`. Writing `r = b - d` and
`A(u) = b - d * exp (-r * u)`, it is
`2 * b * r^4 * exp (-r * (x₁ + 2*x₂)) / (A(x₁)^2 * A(x₂)^2)`.
This specifies the classical likelihood independently of the first-event tree density.
Source: S. Nee, R. M. May and P. H. Harvey, "The reconstructed evolutionary process",
Philosophical Transactions of the Royal Society of London B 344 (1994), 305–311,
Eq. (20), specialized to three tips with both root lineages conditioned to survive;
see also Soewongsono, Holland and O'Reilly (2022), Eq. (27).
Real division is totalized outside the unequal-rate admissible domain. -/
noncomputable def neeThreeTipLikelihood (b d x₁ x₂ : ℝ) : ℝ :=
  2 * b * (b - d) ^ 4 * Real.exp ((d - b) * (x₁ + 2 * x₂)) /
    ((b - d * Real.exp ((d - b) * x₁)) ^ 2 *
      (b - d * Real.exp ((d - b) * x₂)) ^ 2)

/-- **Branch decomposition of the reconstructed birth–death tree likelihood.**
Here `b` denotes speciation rate λ and `d` extinction rate μ.
For constant rates `b > 0`, `d ≥ 0`, `b ≠ d`, a finite binary reconstructed tree of age `t ≥ 0`
has likelihood `(ℓ - 1)! ` times the product of `b * G` over its `k = ℓ - 1` internal edges
(including the stem) and of `D` over its `ℓ` pendant edges. `Admissible` makes internal ages
positive and smaller than their parent ages; thus branch lengths and pendant endpoints are
compatible with a common present. The planar first-event density and Eq. (19)'s factorial
normalization are specified independently of the product formula.

The closed forms equal the hidden-birth series sums (the iterates of the first-event
integrals in Eqs. (20) and (22)), take value one at zero, and satisfy the ODEs (21)
and (23). For the three-tip example with the incoming root
edge ignored, only one speciation factor remains; conditioning both root daughters to survive
recovers the independently specified Nee et al. (1994b), Eq. (20), likelihood
`2 * b * (b-d)^4 * exp ((d-b)*(x₁+2*x₂)) /
  ((b-d*exp ((d-b)*x₁))^2 * (b-d*exp ((d-b)*x₂))^2)`
by dividing the first-event likelihood by `(1 - E(x₂))²`, for `0 < x₁ < x₂` and
positive root-lineage survival probability.

Source: A. C. Soewongsono, B. R. Holland and M. M. O'Reilly,
"The shape of phylogenies under phase-type distributed times to speciation and extinction",
Bulletin of Mathematical Biology 84(10) (2022), 118,
https://doi.org/10.1007/s11538-022-01072-w, Section 2.4: Eq. (19) (factorization),
Eqs. (20)–(21), (25) (`G`), Eqs. (22)–(23), (26) (`D`), Eq. (24) (Kendall extinction),
Eq. (27) (root conditioning), and Appendices 6.4–6.5 (first-event derivations).
Classical likelihood: S. Nee, R. M. May and P. H. Harvey,
"The reconstructed evolutionary process", Philosophical Transactions of the Royal Society
of London B 344 (1994), 305–311, Eq. (20), specialized to three tips. -/
public theorem_wanted likelihood_branch_decomposition (b d t : ℝ) (T : BinaryTree ℝ)
    (hb : 0 < b) (hd : 0 ≤ d) (hbd : b ≠ d) (ht : 0 ≤ t) (hT : Admissible t T) :
    (T.numNodes = T.numLeaves - 1 ∧
      (internalBranches t T).length = T.numNodes ∧
      (pendantBranches t T).length = T.numLeaves) ∧
    Tendsto (fun n => truncatedDensity b d n t T) atTop (𝓝 (treeDensity b d t T)) ∧
    reconstructedLikelihood b d t T = ((T.numLeaves - 1).factorial : ℝ) *
      ((internalBranches t T).map (fun p => b * internalFactor b d p.1 p.2)).prod *
      ((pendantBranches t T).map (pendantFactor b d)).prod ∧
    (∀ z : ℝ, 0 ≤ z → extinctionProb b d z =
      (d - d * Real.exp ((d - b) * z)) / (b - d * Real.exp ((d - b) * z))) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ t → internalFactor b d x 0 = 1) ∧
    pendantFactor b d 0 = 1 ∧
    (∀ x z : ℝ, 0 ≤ x → 0 ≤ z → x + z ≤ t →
      HasSum (fun n => hiddenBirthTerm b d x n z) (internalFactor b d x z) ∧
      internalFactor b d x z ∈ Set.Icc 0 1 ∧
      HasDerivAt (internalFactor b d x)
        (-(b + d) * internalFactor b d x z +
          2 * b * internalFactor b d x z * extinctionProb b d (z + x)) z) ∧
    (∀ z : ℝ, 0 ≤ z → z ≤ t →
      HasSum (fun n => hiddenBirthTerm b d 0 n z) (pendantFactor b d z) ∧
      pendantFactor b d z ∈ Set.Icc 0 1 ∧
      HasDerivAt (pendantFactor b d)
        (-(b + d) * pendantFactor b d z +
          2 * b * extinctionProb b d z * pendantFactor b d z) z) ∧
    (∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < x₂ →
      threeTipLikelihood b d x₁ x₂ =
        2 * (b * internalFactor b d x₁ (x₂ - x₁)) *
          pendantFactor b d x₂ * pendantFactor b d x₁ ^ 2 ∧
      0 < 1 - extinctionProb b d x₂ ∧
      neeThreeTipLikelihood b d x₁ x₂ =
        threeTipLikelihood b d x₁ x₂ / (1 - extinctionProb b d x₂) ^ 2)

end WantedExt.Biology.BranchDecompositionWanted
