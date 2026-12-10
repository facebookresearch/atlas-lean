/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A signing criterion for total unimodularity

Let `A` be a matrix over a commutative ring whose entries are `0`, `1` or `-1` and each of whose
columns has at most two nonzero entries. If a choice of signs `s i ∈ {1, -1}` for the rows makes
`s i * A i j + s k * A k j = 0` whenever `i ≠ k` and both entries are nonzero, then `A` is totally
unimodular (`Matrix.isTotallyUnimodular_of_signing`).

The signed vertex–arc incidence matrix of a directed graph satisfies this with all signs `1`, and
the vertex–edge incidence matrix of a bipartite graph with the signs `1` on one side and `-1` on
the other.

## Main results

* `Matrix.isTotallyUnimodular_of_signing`: the criterion.

## Implementation notes

The proof is the induction on the size of a square submatrix `B` from the proofs of Theorems 8.3
and 8.4 of Schrijver's course notes. If a column of `B` has at most one nonzero entry, the Laplace
expansion along that column (`Matrix.det_succ_column`) leaves one term, a sign times an entry times
a smaller minor. Otherwise each column of `B` holds both nonzero entries of its column of `A`, so
the signed sum of the rows of `B` vanishes, and a nontrivial vanishing row combination with unit
coefficients forces `det B = 0`.

## References

* A. Schrijver, *A Course in Combinatorial Optimization*, lecture notes, version of March 23,
  2017, §8.3 (Theorem 8.3 and its proof, pp. 139–140) and §8.4 (Theorem 8.4 and its proof,
  p. 144).
-/

public section

namespace Matrix

variable {m n R : Type*} [CommRing R]

-- A square matrix has determinant zero when a row combination whose coefficient at some row is a
-- unit vanishes.
private theorem det_eq_zero_of_vecMul_eq_zero {k : Type*} [Fintype k] [DecidableEq k]
    {B : Matrix k k R} {v : k → R} {i₀ : k} (hv : IsUnit (v i₀)) (hB : v ᵥ* B = 0) :
    B.det = 0 := by
  have h : B.det • v = 0 := by
    calc B.det • v = v ᵥ* (B.det • (1 : Matrix k k R)) := by rw [vecMul_smul, vecMul_one]
      _ = v ᵥ* (B * B.adjugate) := by rw [mul_adjugate]
      _ = (v ᵥ* B) ᵥ* B.adjugate := by rw [vecMul_vecMul]
      _ = 0 := by rw [hB, zero_vecMul]
  have hi := congrFun h i₀
  rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact hv.mul_left_eq_zero.mp hi

/-- **A signing criterion for total unimodularity.** Let $A$ be a matrix over a commutative ring
whose entries are $0$, $1$ or $-1$ and each of whose columns has at most two nonzero entries:
for any rows $i_1, i_2, i_3$ at which column $j$ is nonzero, two of them are equal. Let $s$ assign
$1$ or $-1$ to each row so that $s_{i_1} A_{i_1 j} + s_{i_2} A_{i_2 j} = 0$ for every column $j$
and any two distinct rows $i_1, i_2$ at which column $j$ is nonzero. Then $A$ is totally
unimodular: every square submatrix of $A$ has determinant $0$, $1$ or $-1$.

Source: derived here, by the induction on the size of the submatrix with which A. Schrijver,
*A Course in Combinatorial Optimization*, lecture notes, version of March 23, 2017, proves that
the incidence matrices of bipartite graphs (Theorem 8.3, §8.3, pp. 139–140) and of directed
graphs (Theorem 8.4, §8.4, p. 144) are totally unimodular. -/
theorem isTotallyUnimodular_of_signing {A : Matrix m n R} {s : m → R}
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hA : ∀ i j, A i j ∈ Set.range SignType.cast)
    (hcol : ∀ j i₁ i₂ i₃, A i₁ j ≠ 0 → A i₂ j ≠ 0 → A i₃ j ≠ 0 →
      i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃)
    (hsign : ∀ j i₁ i₂, i₁ ≠ i₂ → A i₁ j ≠ 0 → A i₂ j ≠ 0 →
      s i₁ * A i₁ j + s i₂ * A i₂ j = 0) :
    A.IsTotallyUnimodular := by
  intro k
  induction k with
  | zero => intro f g _ _; exact ⟨1, by simp⟩
  | succ k ih =>
    intro f g hf hg
    by_cases hone : ∃ c r₀, ∀ r, A (f r) (g c) ≠ 0 → r = r₀
    · obtain ⟨c, r₀, hr₀⟩ := hone
      have hdet := det_succ_column (A.submatrix f g) c
      rw [Fintype.sum_eq_single r₀ fun r hr => by
        have : A (f r) (g c) = 0 := by
          by_contra h
          exact hr (hr₀ r h)
        simp [this]] at hdet
      rw [hdet, submatrix_submatrix]
      change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
      have hneg : (-1 : R) ∈ MonoidHom.mrange SignType.castHom.toMonoidHom := ⟨-1, by simp⟩
      refine mul_mem (mul_mem (pow_mem hneg _) (hA _ _)) ?_
      exact ih _ _ (hf.comp Fin.succAbove_right_injective)
        (hg.comp Fin.succAbove_right_injective)
    · push Not at hone
      have hv : (fun r => s (f r)) ᵥ* A.submatrix f g = 0 := by
        funext c
        obtain ⟨r₁, h₁, -⟩ := hone c 0
        obtain ⟨r₂, h₂, h₂₁⟩ := hone c r₁
        simp only [vecMul, dotProduct, submatrix_apply, Pi.zero_apply]
        rw [Fintype.sum_eq_add r₁ r₂ (Ne.symm h₂₁) fun r hr => ?_]
        · exact hsign (g c) (f r₁) (f r₂) (hf.ne (Ne.symm h₂₁)) h₁ h₂
        · by_contra hne
          have hA0 : A (f r) (g c) ≠ 0 := fun h => hne (by rw [h, mul_zero])
          rcases hcol (g c) (f r) (f r₁) (f r₂) hA0 h₁ h₂ with h | h | h
          · exact hr.1 (hf h)
          · exact hr.2 (hf h)
          · exact h₂₁ (hf h).symm
      have hunit : IsUnit (s (f 0)) := by
        rcases hs (f 0) with h | h <;> rw [h]
        exacts [isUnit_one, isUnit_one.neg]
      exact ⟨0, by
        rw [det_eq_zero_of_vecMul_eq_zero (v := fun r => s (f r)) (i₀ := 0) hunit hv,
          SignType.coe_zero]⟩

end Matrix
