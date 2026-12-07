/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.SystemsBiology
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.PerturbedLaplacianInverseWanted

open Matrix ProbabilityTheory MathlibExt.Biology.Dynamics.SystemsBiology

/-- A strongly connected column-convention Laplacian agreeing with `P` outside row `j`
and column `i`. -/
def IsCofactorCompletion {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (i j : ι)
    (H : Matrix ι ι ℝ) : Prop :=
  IsRateMatrix Hᵀ ∧ IsIrreducible Hᵀ ∧
    ∀ a b, a ≠ j → b ≠ i → H a b = P a b

/-- A strongly connected column-convention Laplacian on the original vertices and one
additional vertex `none`, with original block `P`. Outgoing edges from `none` are
permitted, subject to strong connectivity. -/
def IsPerturbationExtension {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ)
    (K : Matrix (Option ι) (Option ι) ℝ) : Prop :=
  IsRateMatrix Kᵀ ∧ IsIrreducible Kᵀ ∧
    ∀ a b, K (some a) (some b) = P a b

/-- Every nonsingular perturbed directed Laplacian `P = L - diagonal δ`, with nonnegative
perturbations, has an entrywise nonpositive inverse. Here `IsRateMatrix Lᵀ` expresses
nonnegative off-diagonal entries and zero column sums; strong connectivity is not required
for this conclusion.

If the positive-weight digraph of `L` is strongly connected, the inverse is strictly negative.
Strongly connected auxiliary Laplacians exist, and for every admissible choice the entry
`(P⁻¹) i j` is minus the spanning in-tree weight at `i` in a completion outside row `j` and
column `i`, divided by the spanning in-tree weight at the added vertex in an extension of `P`.
The transposes in `treeWeight` convert the column convention to its row convention.

Source: I. Mirzaev and D. M. Bortz, *Laplacian Dynamics with Synthesis and Degradation*,
Bull. Math. Biol. 77(6) (2015) 1013–1045, https://doi.org/10.1007/s11538-015-0075-7, §4.1,
Eqs. (32)–(34) and the display after (34) (strongly connected case), and §4.2, Eq. (35)
(general case); preprint arXiv:1404.6477, https://doi.org/10.48550/arXiv.1404.6477. The
numerator rebuilds row `j`, the row that the minor of `(P⁻¹) i j` deletes, where the display
after (34) rebuilds row `i`.
-/
public theorem_wanted inverse_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L P : Matrix ι ι ℝ) (δ : ι → ℝ) (hL : IsRateMatrix Lᵀ)
    (hδ : ∀ i, 0 ≤ δ i) (hP : P = L - diagonal δ) (hnonsingular : IsUnit P) :
    (∀ i j, (P⁻¹) i j ≤ 0) ∧
      (IsIrreducible Lᵀ →
        (∃ K : Matrix (Option ι) (Option ι) ℝ, IsPerturbationExtension P K) ∧
        ∀ i j,
          (∃ H : Matrix ι ι ℝ, IsCofactorCompletion P i j H) ∧
          (P⁻¹) i j < 0 ∧
          ∀ (H : Matrix ι ι ℝ) (K : Matrix (Option ι) (Option ι) ℝ),
            IsCofactorCompletion P i j H → IsPerturbationExtension P K →
              (P⁻¹) i j = -(treeWeight Hᵀ i) / treeWeight Kᵀ none)

end WantedExt.Biology.PerturbedLaplacianInverseWanted
