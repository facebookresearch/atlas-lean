/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Two-taxon identifiability of strand-symmetric Markov models -/

@[expose] public section

namespace WantedExt.Biology.StrandSymmetricIdentifiabilityWanted

/-- In the nucleotide order `0 = A`, `1 = C`, `2 = G`, `3 = T`, simultaneous
complementation of the root and leaf states preserves each transition probability. -/
def StrandSymmetric (P : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j, P i.rev j.rev = P i j

/-- Strictly positive root frequencies with distinct complementary-frequency ratios.
Normalization is imposed separately. -/
def CompositionallyAsymmetric (π : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧
    π 0 ≠ π 3 ∧
    π 1 ≠ π 2 ∧
    π 0 / π 3 ≠ π 1 / π 2 ∧
    π 0 / π 3 ≠ π 2 / π 1

/-- In a two-taxon discrete Markov model, invertible strand-symmetric stochastic
transitions and a compositionally asymmetric root distribution are identifiable
from the joint leaf distribution, up to one common permutation of hidden root states.
The eight allowed permutations commute with nucleotide complementation: they may
exchange the complementary pairs and independently exchange the states within each pair.
Only root indices (the transition matrices' rows) are permuted; leaf indices stay fixed.

Source: Benjamin D. Kaehler, "Full Reconstruction of Non-Stationary Strand-Symmetric
Models on Rooted Phylogenies", arXiv:1610.05057 (2016), Section 3, Definitions 3.1–3.2
and Lemma 3.1, https://doi.org/10.48550/arXiv.1610.05057. -/
public theorem_wanted parameters_identifiable
    (π π' : Fin 4 → ℝ) (Pa Pb Pa' Pb' : Matrix (Fin 4) (Fin 4) ℝ)
    (hπ_sum : ∑ i, π i = 1) (hπ_asymmetric : CompositionallyAsymmetric π)
    (hPa_stochastic : Pa ∈ Matrix.rowStochastic ℝ (Fin 4))
    (hPb_stochastic : Pb ∈ Matrix.rowStochastic ℝ (Fin 4))
    (hPa_symmetric : StrandSymmetric Pa) (hPb_symmetric : StrandSymmetric Pb)
    (hPa_invertible : IsUnit Pa) (hPb_invertible : IsUnit Pb)
    (hπ'_sum : ∑ i, π' i = 1) (hπ'_asymmetric : CompositionallyAsymmetric π')
    (hPa'_stochastic : Pa' ∈ Matrix.rowStochastic ℝ (Fin 4))
    (hPb'_stochastic : Pb' ∈ Matrix.rowStochastic ℝ (Fin 4))
    (hPa'_symmetric : StrandSymmetric Pa') (hPb'_symmetric : StrandSymmetric Pb')
    (hPa'_invertible : IsUnit Pa') (hPb'_invertible : IsUnit Pb')
    (hjoint : Pb.transpose * Matrix.diagonal π * Pa =
      Pb'.transpose * Matrix.diagonal π' * Pa') :
    ∃ σ : Equiv.Perm (Fin 4), Commute σ Fin.revPerm ∧
      (∀ i, π' i = π (σ i)) ∧
      (∀ i j, Pa' i j = Pa (σ i) j) ∧
      (∀ i j, Pb' i j = Pb (σ i) j)

end WantedExt.Biology.StrandSymmetricIdentifiabilityWanted
