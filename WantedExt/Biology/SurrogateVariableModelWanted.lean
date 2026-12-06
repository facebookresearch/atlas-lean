/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.RealSVD

@[expose] public section

namespace WantedExt.Biology.SurrogateVariableModelWanted

/-- **Surrogate variables for expression heterogeneity.** For arbitrary effects `g` of `L`
unmodeled factors across `n` arrays and gene-specific coefficients `γ` for `m` genes, the
heterogeneity `∑ ℓ, γ ℓ i * g ℓ j` can be represented by `K ≤ L` and `K ≤ n` surrogate vectors.
They may be chosen as all columns of the right orthogonal factor with nonzero singular values
in any real singular value decomposition of the heterogeneity matrix, with coefficients from
`U Σ`. The bijection `e` enumerates exactly these columns.

Orthonormality strengthens the source's mutual orthogonality by normalizing the vectors.
The SVD hypotheses are supplied for every heterogeneity matrix by
`MathlibExt.LinearAlgebra.Matrix.RealSVDWanted.real_singular_value_decomposition`.
No independence of the original factors or bound `L ≤ n` is assumed. The contextual condition
`n < m` is unnecessary. In the expression model
`x i j = μ i + f i (y j) + ∑ ℓ, γ ℓ i * g ℓ j + eStar i j`, the baseline, arbitrary nonlinear
primary effects, and noise are unchanged by this replacement. Zero coefficients allow factors
not to affect a gene. The source's approximately independent noise has no exact specification
and is not needed for this deterministic statement; only the surrogate span needs estimation.

Source: J. T. Leek and J. D. Storey, "Capturing Heterogeneity in Gene Expression Studies by
Surrogate Variable Analysis", PLoS Genetics 3 (2007), e161, Materials and Methods,
"Statistical model for SVA", https://doi.org/10.1371/journal.pgen.0030161. -/
theorem_wanted exists_surrogateVariables_of_svd (m n L : ℕ)
    (g : Fin L → Fin n → ℝ) (γ : Fin L → Fin m → ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (σ : Fin n → ℝ) (hσ_nonneg : ∀ j : Fin n, 0 ≤ σ j)
    (hσ_zero : ∀ j : Fin n, m ≤ j.val → σ j = 0)
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : Matrix.of (fun i j => ∑ ℓ : Fin L, γ ℓ i * g ℓ j) =
      U * Matrix.of (fun i j => if i.val = j.val then σ j else 0) * Matrix.transpose V) :
    ∃ (K : ℕ) (h : Fin K → Fin n → ℝ) (lam : Fin K → Fin m → ℝ)
        (e : Fin K ≃ {k : Fin n // σ k ≠ 0}),
      K ≤ L ∧ K ≤ n ∧
      (∀ k k' : Fin K, ∑ j : Fin n, h k j * h k' j = if k = k' then 1 else 0) ∧
      (∀ (i : Fin m) (j : Fin n),
        ∑ ℓ : Fin L, γ ℓ i * g ℓ j = ∑ k : Fin K, lam k i * h k j) ∧
      (∀ (k : Fin K) (j : Fin n), h k j = V j (e k).val) ∧
      (∀ (k : Fin K) (i : Fin m), lam k i =
        (U * Matrix.of (fun (r : Fin m) (s : Fin n) =>
          if r.val = s.val then σ s else 0)) i (e k).val)

end WantedExt.Biology.SurrogateVariableModelWanted
