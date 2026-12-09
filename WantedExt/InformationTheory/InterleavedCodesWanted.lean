/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode

@[expose] public section

namespace InformationTheory.InterleavedCodesWanted

open scoped BigOperators
open Cslib.CodingTheory

/-- The submodule of matrices whose rows belong to the base code. -/
def interleavedCode {R M ι κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (C : Submodule R (ι → M)) : Submodule R (ι → κ → M) :=
  ⨅ r : κ, C.comap ((LinearMap.proj (R := R) (φ := fun _ : κ ↦ M) r).compLeft ι)

/-- **Interleaved linear codes.** For a linear code in an `R`-module with finite coordinate
and row types, interleaving consists exactly of matrices whose every row is a codeword.
Hamming distance over the block alphabet counts columns in which some row differs.
For nonempty rows, interleaving preserves minimum distance; arbitrary finite linear
combinations of rows remain in the base code, including when the row type is empty.

Minimum distances are infima in `ℕ∞` over distinct pairs, hence `⊤` when there is no
such pair. Decidable equality is used to compute Hamming distance. The field specialization
uses the existing `LinearCode` and `LinearCode.minDist` definitions.

Sources: E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
*Proximity Gaps for Reed-Solomon Codes*, Journal of the ACM, 2023;
V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*, draft book, 2019. -/
public theorem_wanted interleaved_linear_codes
    {R M ι κ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [Fintype ι] [Fintype κ] [DecidableEq M] (C : Submodule R (ι → M)) :
    (∀ W : ι → κ → M, W ∈ interleavedCode C ↔ ∀ r, (fun i ↦ W i r) ∈ C) ∧
    (∀ W V : ι → κ → M,
      hammingDist W V = (Finset.univ.filter fun i ↦ ∃ r, W i r ≠ V i r).card) ∧
    (Nonempty κ →
      (⨅ (W ∈ interleavedCode (κ := κ) C) (V ∈ interleavedCode (κ := κ) C)
        (_ : W ≠ V), (hammingDist W V : ℕ∞)) =
      ⨅ (x ∈ C) (y ∈ C) (_ : x ≠ y), (hammingDist x y : ℕ∞)) ∧
    (∀ W : ι → κ → M, W ∈ interleavedCode C →
      ∀ a : κ → R, (∑ r, a r • (fun i ↦ W i r)) ∈ C) ∧
    (∀ (F : Type*) [Field F] [DecidableEq F] (D : LinearCode F ι), Nonempty κ →
      (⨅ (W ∈ interleavedCode (κ := κ) D) (V ∈ interleavedCode (κ := κ) D)
        (_ : W ≠ V), (hammingDist W V : ℕ∞)) = D.minDist)

end InformationTheory.InterleavedCodesWanted
