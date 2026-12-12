/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.QuantumInformation.Finite.KnillLaflamme
public import PhyslibExt.QuantumMechanics.HarmonicOscillator.EigenstatesOrthonormal

@[expose] public section

noncomputable section

open scoped BigOperators Matrix lp

namespace MathlibExt.QuantumInformation.BinomialBosonicCodesWanted

/-- The parity-selected binomial codeword in the single-mode Fock space:
`|W_σ⟩ = (1 / sqrt(2^N)) ∑ sqrt(C(N+1,p)) |p*(S+1)⟩`, where the sum runs over
`0 ≤ p ≤ N+1` with `p % 2 = σ.val`. Thus the normalization is `1 / sqrt(2^N)`,
the binomial amplitudes are `sqrt(C(N+1,p))`, and the occupied Fock positions are
`p*(S+1)`, with spacing `S+1`. -/
def binomialCodeword (S N : ℕ) (σ : Fin 2) : ℓ²(ℕ, ℂ) :=
  (Real.sqrt ((2 : ℝ) ^ N) : ℂ)⁻¹ •
    ∑ p ∈ (Finset.range (N + 2)).filter (fun p => p % 2 = σ.val),
      (Real.sqrt (Nat.choose (N + 1) p : ℝ) : ℂ) • lp.single 2 (p * (S + 1)) 1

/-- The annihilation matrix on occupations `0, …, K - 1`, indexed by `i j : Fin K`.
Its `(i, j)` entry is `(Real.sqrt (j.val : ℝ) : ℂ)` when `i.val + 1 = j.val`,
and zero otherwise. -/
def fockAnnihilation (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  fun i j => if i.val + 1 = j.val then (Real.sqrt (j.val : ℝ) : ℂ) else 0

/-- The photon-number matrix on occupations `0, …, K - 1`:
`Matrix.diagonal (fun i => (i.val : ℂ))`, indexed by `i : Fin K`, with diagonal
entries `(i.val : ℂ)` and zero off-diagonal entries. -/
def fockNumber (K : ℕ) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal (fun i => (i.val : ℂ))

/-- The three indexed families of error matrices: loss powers
`fockAnnihilation K ^ ℓ` for `0 ≤ ℓ ≤ L`, gain powers `(fockAnnihilation K)ᴴ ^ g`
for `0 ≤ g ≤ G`, and number powers `fockNumber K ^ d` for `0 ≤ d ≤ D`.
The gain matrix is the conjugate transpose of the annihilation matrix. The indices
are `Fin (L + 1)`, `Fin (G + 1)`, and `Fin (D + 1)`, respectively, and each zero
power is the identity matrix on `Fin K`. -/
def binomialErrors (L G D K : ℕ) :
    Fin (L + 1) ⊕ (Fin (G + 1) ⊕ Fin (D + 1)) → Matrix (Fin K) (Fin K) ℂ :=
  Sum.elim (fun ℓ => fockAnnihilation K ^ ℓ.val)
    (Sum.elim (fun g => (fockAnnihilation K)ᴴ ^ g.val)
      (fun d => fockNumber K ^ d.val))

/-- **Binomial bosonic codes and exact photon-loss recovery.** For natural loss, gain, and
number-error orders `L`, `G`, `D`, with `1 ≤ L + G + D`, put `S = L + G`,
`N = max (max L G) (2 * D)`, and `M = (N + 1) * (S + 1)`. The two normalized parity
binomial superpositions are orthonormal, have finite photon-number expectation and support
at most `M`, with `M` attained by one codeword. Their number moments agree through order `N`.
Every pair of errors in the union of powers through `L`, `G`, and `D` has zero cross-codeword
matrix element and equal diagonal matrix elements. The orthogonal projector onto their span
therefore admits an exact recovery channel in the existing `KnillLaflamme.IsCorrectable` sense.

The matrix realization uses occupations through `M + G`, so every specified gain error acts
on the codewords without truncation. The Fock space is the full `ℓ²(ℕ, ℂ)`; the finite matrices
encode the action of every specified error on these codewords. A finite
recovery extends to the full Fock space by the identity on the complementary sector. The
nontriviality hypothesis is the page's stated condition, ensuring `N ≥ 1`.

Source: M. H. Michael et al., *New class of quantum error-correcting codes for a bosonic mode*,
Phys. Rev. X 6 (2016), 031006, Section II, equations (5)–(10) and Table I,
https://doi.org/10.1103/PhysRevX.6.031006. -/
public theorem_wanted binomial_bosonic_codes (L G D : ℕ) (h_nontrivial : 1 ≤ L + G + D) :
    let S := L + G
    let N := max (max L G) (2 * D)
    let M := (N + 1) * (S + 1)
    let K := M + G + 1
    let W := binomialCodeword S N
    let V : Fin 2 → Fin K → ℂ := fun σ i => W σ i.val
    let E := binomialErrors L G D K
    let P : Matrix (Fin K) (Fin K) ℂ :=
      ∑ σ : Fin 2, Matrix.vecMulVec (V σ) (star (V σ))
    1 ≤ N ∧
    Orthonormal ℂ W ∧
    (∀ σ n, M < n → W σ n = 0) ∧
    (∃ σ, W σ M ≠ 0) ∧
    (∀ σ, Summable (fun n : ℕ => (n : ℝ) * Complex.normSq (W σ n))) ∧
    (∀ k : ℕ, k ≤ N →
      dotProduct (star (V 0)) ((fockNumber K ^ k).mulVec (V 0)) =
        dotProduct (star (V 1)) ((fockNumber K ^ k).mulVec (V 1))) ∧
    (∀ a b,
      dotProduct (star (V 0)) (((E a)ᴴ * E b).mulVec (V 1)) = 0 ∧
      dotProduct (star (V 0)) (((E a)ᴴ * E b).mulVec (V 0)) =
        dotProduct (star (V 1)) (((E a)ᴴ * E b).mulVec (V 1))) ∧
    Pᴴ = P ∧ P * P = P ∧
    LinearMap.range P.toLin' = Submodule.span ℂ (Set.range V) ∧
    Finite.KnillLaflamme.IsCorrectable P E

end MathlibExt.QuantumInformation.BinomialBosonicCodesWanted
