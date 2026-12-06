/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron

/-!
# Nonnegative eigenvectors of a positive matrix

Let `A` be a real square matrix with positive entries, and `w` a vector with positive entries such
that `A w = r w`. Every nonzero real eigenvector of `A` with nonnegative entries has the eigenvalue
`r` and is a positive multiple of `w`, and `r` is the Perron root of `A`: it is positive, and every
complex eigenvalue of `A` has modulus at most `r`.

## Main results

* `MetaMathlibExt.Matrix.isIrreducible_of_pos`, `MetaMathlibExt.Matrix.isSupportIrreducible_of_pos`:
  a matrix with positive entries is irreducible, in both senses.
* `MetaMathlibExt.Matrix.eigenvalue_eq_and_exists_pos_smul_of_pos`: the nonnegative nonzero
  eigenvectors of `A` are the positive multiples of `w`, with the eigenvalue `r`.
* `MetaMathlibExt.Matrix.pos_and_norm_le_of_mem_spectrum_of_pos`: `r > 0`, and `‖μ‖ ≤ r` for
  every complex eigenvalue `μ` of `A`.
-/

@[expose] public section

open scoped Matrix

namespace MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

omit [Fintype ι] in
/-- **A positive matrix is irreducible.** A real square matrix on a finite index type whose entries
are all positive is irreducible in the sense of `Matrix.IsIrreducible`.

Source: derived here: its first power already has positive entries. -/
theorem isIrreducible_of_pos [Finite ι] (hA : ∀ i j, 0 < A i j) : A.IsIrreducible := by
  have := Fintype.ofFinite ι
  classical
  exact (Matrix.isIrreducible_iff_exists_pow_pos fun i j => (hA i j).le).2
    fun i j => ⟨1, one_pos, by simpa using hA i j⟩

omit [Fintype ι] in
/-- **A positive matrix is support-irreducible.** A real square matrix whose entries are all
positive is support-irreducible in the sense of `IsSupportIrreducible`.

Source: derived here: two distinct indices are joined by one nonzero off-diagonal entry. -/
theorem isSupportIrreducible_of_pos (hA : ∀ i j, 0 < A i j) : IsSupportIrreducible A :=
  fun i j => by
    by_cases h : i = j
    · subst h
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨h, (hA i j).ne'⟩

/-- **Nonnegative eigenvectors of a positive matrix.** Let `A` be a real square matrix with
positive entries on a finite index type, and `w` a vector with positive entries such that
`A w = r w`. If `u` is a nonzero vector with nonnegative entries and `A u = μ u`, then `μ = r` and
`u = c w` for some `c > 0`.

Source: derived here: a positive left eigenvector of `A`, from
`IsSupportIrreducible.exists_perron`, has a positive dot product with `u` and with `w`, so `μ` and
`r` are both its eigenvalue (`eigenvalue_eq_of_dotProduct_ne_zero`), and
`IsSupportIrreducible.eq_smul_of_mulVec_eq_smul` makes `u` a multiple of `w`. -/
theorem eigenvalue_eq_and_exists_pos_smul_of_pos (hA : ∀ i j, 0 < A i j) {r μ : ℝ}
    {w u : ι → ℝ} (hw : ∀ i, 0 < w i) (hAw : A *ᵥ w = r • w) (hu : ∀ i, 0 ≤ u i)
    (hu0 : u ≠ 0) (hAu : A *ᵥ u = μ • u) : μ = r ∧ ∃ c : ℝ, 0 < c ∧ u = c • w := by
  have hirr := isSupportIrreducible_of_pos hA
  have hW : ∀ i j, i ≠ j → 0 ≤ A i j := fun i j _ => (hA i j).le
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := Function.ne_iff.1 hu0
  have huk : 0 < u k := lt_of_le_of_ne (hu k) (Ne.symm hk)
  have : Nonempty ι := ⟨k⟩
  obtain ⟨s, z, -, hz, -, -, hzA⟩ := hirr.exists_perron hW
  have hzu : 0 < z ⬝ᵥ u := Finset.sum_pos' (fun i _ => mul_nonneg (hz i).le (hu i))
    ⟨k, Finset.mem_univ k, mul_pos (hz k) huk⟩
  have hzw : 0 < z ⬝ᵥ w := Finset.sum_pos (fun i _ => mul_pos (hz i) (hw i)) Finset.univ_nonempty
  have hμr : μ = r := (eigenvalue_eq_of_dotProduct_ne_zero hzu.ne' hAu hzA).trans
    (eigenvalue_eq_of_dotProduct_ne_zero hzw.ne' hAw hzA).symm
  refine ⟨hμr, ?_⟩
  obtain ⟨a, ha⟩ := hirr.eq_smul_of_mulVec_eq_smul hW hw hAw (hμr ▸ hAu)
  have hak : u k = a * w k := by rw [ha]; rfl
  refine ⟨a, ?_, ha⟩
  by_contra hneg
  have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (hw k).le
  linarith

/-- **The eigenvalue of a positive eigenvector is the Perron root.** Let `A` be a real square
matrix with positive entries on a nonempty finite index type, and `w` a vector with positive
entries such that `A w = r w`. Then `r > 0`, and every complex eigenvalue `μ` of `A` (a point of
the spectrum of its complexification) has `‖μ‖ ≤ r`.

Source: derived here from `Matrix.IsIrreducible.perron_frobenius`, whose positive eigenvector has
the eigenvalue `r` by `eigenvalue_eq_and_exists_pos_smul_of_pos`. -/
theorem pos_and_norm_le_of_mem_spectrum_of_pos [DecidableEq ι] [Nonempty ι]
    (hA : ∀ i j, 0 < A i j) {r : ℝ} {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hAw : A *ᵥ w = r • w) :
    0 < r ∧ ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), ‖μ‖ ≤ r := by
  obtain ⟨s, v, hs, hv, hAv, hbound⟩ := (isIrreducible_of_pos hA).perron_frobenius
  have hv0 : v ≠ 0 := fun h => by
    obtain ⟨i⟩ := ‹Nonempty ι›
    simpa [h] using hv i
  obtain ⟨hsr, -⟩ :=
    eigenvalue_eq_and_exists_pos_smul_of_pos hA hw hAw (fun i => (hv i).le) hv0 hAv
  subst hsr
  refine ⟨hs, fun μ hμ => hbound μ ?_⟩
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one] at hμ
  exact hμ

end MetaMathlibExt.Matrix
