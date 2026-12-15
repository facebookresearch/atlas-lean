/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Chains of generalized eigenvectors of a matrix

For a square matrix `A` over a field, an eigenvalue `μ` and the shifted matrix `N = A - μ • 1`,
a vector `w` with `N ^ k` killing `w` while `N ^ (k - 1)` does not generates the chain
`v 1, …, v k` with `v k = w` and `v j = N * v (j + 1)`.

## Main definitions

* `genEigenChain`: the chain of generalized eigenvectors ending at a given vector.

## Main results

* `genEigenChain_last` and `genEigenChain_eq_mulVec_succ`: the two defining relations.
* `eq_genEigenChain`: those two relations determine the chain.
* `genEigenChain_zero_ne_zero` and `mulVec_genEigenChain_zero`: under the two shifted-power
  conditions the chain starts at an eigenvector of `A` for `μ`.
-/

@[expose] public section

namespace MathlibExt.LinearAlgebra.GenEigenChain

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- **Chain of generalized eigenvectors at one eigenvalue.** For a square matrix `A` over a
field, a scalar `μ`, a length `k` and a vector `w`, the chain ending at `w` is the family
`v : Fin k → (Fin n → K)` whose entry at the position `j`, counted from `0`, is
`N ^ (k - 1 - j)` applied to `w`, where `N = A - μ • 1` is the shifted matrix. The last entry
is `w` itself and each earlier entry is `N` applied to its successor, so the chain written
`v 1, …, v k` in the usual one-based numbering satisfies `v k = w` and `v j = N v (j + 1)`.

The intended use fixes `k ≥ 1` and a `w` with `N ^ k * w = 0` and `N ^ (k - 1) * w ≠ 0`; the
definition itself puts no condition on `A`, `μ`, `k` or `w`.

Source: the chain relations are those of J. Lebl, *Notes on Diffy Qs: Differential Equations for
Engineers*, edition 6, version 6.11, §3.7.2, p. 166, immediately after Example 3.7.2, where they
are stated for a real matrix; they are taken here over an arbitrary field. -/
def genEigenChain (A : Matrix (Fin n) (Fin n) K) (μ : K) (k : ℕ) (w : Fin n → K)
    (j : Fin k) : Fin n → K :=
  ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ (k - 1 - (j : ℕ))).mulVec w

/-- **The chain ends at its generating vector.** The last entry of the chain of generalized
eigenvectors ending at `w` is `w`. -/
theorem genEigenChain_last (A : Matrix (Fin n) (Fin n) K) (μ : K) {k : ℕ} (hk : 0 < k)
    (w : Fin n → K) :
    genEigenChain A μ k w ⟨k - 1, by omega⟩ = w := by
  simp [genEigenChain]

/-- **The chain steps by the shifted matrix.** Each entry of the chain other than the last is
the shifted matrix `N = A - μ • 1` applied to the next entry. -/
theorem genEigenChain_eq_mulVec_succ (A : Matrix (Fin n) (Fin n) K) (μ : K) {k : ℕ}
    (w : Fin n → K) (j : Fin k) (hj : (j : ℕ) + 1 < k) :
    genEigenChain A μ k w j =
      (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec
        (genEigenChain A μ k w ⟨(j : ℕ) + 1, hj⟩) := by
  have hpow : k - 1 - (j : ℕ) = (k - 1 - ((j : ℕ) + 1)) + 1 := by omega
  simp only [genEigenChain, hpow, pow_succ']
  rw [← mulVec_mulVec]

/-- **The two relations determine the chain.** A family `v : Fin k → (Fin n → K)` whose last
entry is `w` and each of whose other entries is `A - μ • 1` applied to its successor is the
chain of generalized eigenvectors ending at `w`. -/
theorem eq_genEigenChain {A : Matrix (Fin n) (Fin n) K} {μ : K} {k : ℕ} {w : Fin n → K}
    {v : Fin k → Fin n → K} (hk : 0 < k) (hlast : v ⟨k - 1, by omega⟩ = w)
    (hstep : ∀ (j : Fin k) (hj : (j : ℕ) + 1 < k),
      v j = (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec (v ⟨(j : ℕ) + 1, hj⟩)) :
    v = genEigenChain A μ k w := by
  have key : ∀ d j (hjk : j < k), k - 1 - j = d →
      v ⟨j, hjk⟩ = genEigenChain A μ k w ⟨j, hjk⟩ := by
    intro d
    induction d with
    | zero =>
      intro j hjk hd
      have hjk' : j = k - 1 := by omega
      subst hjk'
      rw [hlast, genEigenChain_last A μ hk w]
    | succ d ih =>
      intro j hjk hd
      have hj' : j + 1 < k := by omega
      rw [hstep ⟨j, hjk⟩ hj', ih (j + 1) hj' (by omega),
        genEigenChain_eq_mulVec_succ A μ w ⟨j, hjk⟩ hj']
  funext j
  obtain ⟨j, hjk⟩ := j
  exact key _ j hjk rfl

/-- **The chain starts at a nonzero vector.** If `N ^ (k - 1)` does not kill `w`, where
`N = A - μ • 1`, the first entry of the chain ending at `w` is nonzero. -/
theorem genEigenChain_zero_ne_zero {A : Matrix (Fin n) (Fin n) K} {μ : K} {k : ℕ}
    {w : Fin n → K} (hk : 0 < k)
    (hne : ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ (k - 1)).mulVec w ≠ 0) :
    genEigenChain A μ k w ⟨0, hk⟩ ≠ 0 := by
  simpa [genEigenChain] using hne

/-- **The chain starts at an eigenvector.** If `N ^ k` kills `w`, where `N = A - μ • 1`, the
first entry `v` of the chain ending at `w` satisfies `A * v = μ • v`; with the previous result
it is an eigenvector of `A` for the eigenvalue `μ`. -/
theorem mulVec_genEigenChain_zero {A : Matrix (Fin n) (Fin n) K} {μ : K} {k : ℕ}
    {w : Fin n → K} (hk : 0 < k)
    (hzero : ((A - μ • (1 : Matrix (Fin n) (Fin n) K)) ^ k).mulVec w = 0) :
    A.mulVec (genEigenChain A μ k w ⟨0, hk⟩) =
      μ • genEigenChain A μ k w ⟨0, hk⟩ := by
  have hk' : k - 1 - 0 + 1 = k := by omega
  have hstep : (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec
      (genEigenChain A μ k w ⟨0, hk⟩) = 0 := by
    simp only [genEigenChain]
    rw [mulVec_mulVec, ← pow_succ', hk', hzero]
  have hsub : (A - μ • (1 : Matrix (Fin n) (Fin n) K)).mulVec
      (genEigenChain A μ k w ⟨0, hk⟩) =
      A.mulVec (genEigenChain A μ k w ⟨0, hk⟩) -
        μ • genEigenChain A μ k w ⟨0, hk⟩ := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
  rw [hsub, sub_eq_zero] at hstep
  exact hstep

end MathlibExt.LinearAlgebra.GenEigenChain
