/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Factorization.NMF
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Biology.MutationCatalogueNMFWanted

open Cslib.MachineLearning.NMF

/-- **Frobenius-norm non-negative factorization of a mutation catalogue.** The rows of the
catalogue `A` index the 96 somatic single-base substitution classes: six base substitutions
refined by the four possible bases at each immediately flanking 5′ and 3′ position, so
`Fintype.card (Fin 6 × Fin 4 × Fin 4) = 96`; its columns index `M` samples. At fixed rank `k`,
signature extraction attains the minimum of half the squared Frobenius distance
(`Cslib.MachineLearning.NMF.objective`, the unscaled loss) over entrywise-nonnegative factors:
the columns of `W` are the `k` mutational signatures (nonnegative profiles over the 96 classes),
the rows of `H` are the per-sample exposures to those signatures, and `U` is the residual with
`A = W * H + U`. The reconstruction satisfies `(W * H) n m = ∑ j, W n j * H j m`, so each
sample's catalogue is a nonnegative mixture of the same `k` signatures. Finiteness is automatic
(`Fin` and product `Fintype` instances); no nonemptiness is imposed, so `k = 0` gives the zero
mixture.

Sources: S. Nik-Zainal, L. B. Alexandrov, D. C. Wedge et al., "Mutational processes molding
the genomes of 21 breast cancers", Cell 149:979-993 (2012), Extended Experimental Procedures,
"Nonnegative matrix factorization", https://doi.org/10.1016/j.cell.2012.04.024;
D. D. Lee and H. S. Seung, "Learning the parts of objects by non-negative matrix
factorization", Nature 401:788-791 (1999), https://doi.org/10.1038/44565. -/
theorem_wanted mutationCatalogueNMF
    (M k : ℕ) (A : Matrix (Fin 6 × Fin 4 × Fin 4) (Fin M) ℝ)
    (hA : ∀ n m, 0 ≤ A n m) :
    Fintype.card (Fin 6 × Fin 4 × Fin 4) = 96 ∧
    ∃ W : Matrix (Fin 6 × Fin 4 × Fin 4) (Fin k) ℝ,
    ∃ H : Matrix (Fin k) (Fin M) ℝ,
    ∃ U : Matrix (Fin 6 × Fin 4 × Fin 4) (Fin M) ℝ,
      (∀ n j, 0 ≤ W n j) ∧
      (∀ j m, 0 ≤ H j m) ∧
      A = W * H + U ∧
      (∀ n m, (W * H) n m = ∑ j, W n j * H j m) ∧
      ∀ (W' : Matrix (Fin 6 × Fin 4 × Fin 4) (Fin k) ℝ)
        (H' : Matrix (Fin k) (Fin M) ℝ),
        (∀ n j, 0 ≤ W' n j) → (∀ j m, 0 ≤ H' j m) →
          objective A W H / 2 ≤ objective A W' H' / 2

end WantedExt.Biology.MutationCatalogueNMFWanted
