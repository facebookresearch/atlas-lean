/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.GMMDSZeroPatterns
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Combinatorics.Hall.Basic

/-!
# Maximal minors of a generic matrix with prescribed zeros
-/

public section

namespace Cslib.CodingTheory.GMMDS

/-- **Maximal minors of the generic matrix of a GM-MDS pattern.** Let $0 < k \le n$ and let $F$
be a field. Prescribe zero sets $Z_i$ in the rows of a $k\times n$ matrix, with
$|I|+|\bigcap_{i\in I} Z_i|\le k$ for every nonempty row set $I$. Put an independent variable
over $F$ in each remaining position. Every minor on $k$ distinct columns is a nonzero polynomial.
The size assumptions retain the usual MDS setting: selecting the columns already forces $k\le n$,
and the determinant of the empty minor is $1$.

Source: S. Lovett, [*MDS matrices over small fields: A proof of the GM-MDS
conjecture*](https://arxiv.org/pdf/1803.02523v2), arXiv:1803.02523v2 (March 2018), §1, p. 2,
condition $(\star)$ and the following paragraph (states it over the large finite field of its
probabilistic argument); the source does not state it over an arbitrary field. -/
theorem det_generic_submatrix_ne_zero (F : Type*) [Field F] {k n : ℕ}
    (_hk : 0 < k) (_hkn : k ≤ n) (Z : Fin k → Finset (Fin n)) (hZ : IsAdmissible Z)
    (cols : Fin k ↪ Fin n) :
    let G : Matrix (Fin k) (Fin n) (MvPolynomial (Fin k × Fin n) F) :=
      Matrix.of fun i j ↦ if j ∈ Z i then 0 else MvPolynomial.X (i, j)
    (G.submatrix id cols).det ≠ 0 := by
  classical
  intro G hzero
  -- The selected columns missed by a row set embed in its common prescribed zeros.
  obtain ⟨f, hf, hfree⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective
    (fun (i j : Fin k) ↦ cols j ∉ Z i)).mp (by
      intro I
      rcases I.eq_empty_or_nonempty with rfl | hI
      · simp
      let N := Finset.univ.filter fun j ↦ ∃ i ∈ I, cols j ∉ Z i
      have hsub : Nᶜ.map cols ⊆ Finset.univ.filter (fun j ↦ ∀ i ∈ I, j ∈ Z i) := by
        intro j hj
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
        simpa [N] using ha
      have h := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_compl, Fintype.card_fin] at h
      have := hZ I hI
      calc I.card ≤ N.card := by omega
           _ = _ := congrArg Finset.card (Finset.ext fun j ↦ by simp [N]))
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  -- Specializing the matched variables to one and all others to zero gives a permutation matrix.
  let φ : MvPolynomial (Fin k × Fin n) F →+* F :=
    MvPolynomial.eval fun p ↦ if cols (σ p.1) = p.2 then 1 else 0
  have he : (φ.mapMatrix (G.submatrix id cols)).submatrix id σ = 1 := by
    ext i j
    change φ (if cols (σ j) ∈ Z i then 0 else MvPolynomial.X (i, cols (σ j))) = _
    by_cases hij : i = j
    · subst j
      simp [φ, σ, hfree i]
    · have hne : cols (σ i) ≠ cols (σ j) := fun h ↦ hij (σ.injective (cols.injective h))
      split <;> simp [φ, hne, hij]
  have h := congrArg Matrix.det he
  rw [Matrix.det_permute', ← φ.map_det, hzero, map_zero, mul_zero, Matrix.det_one] at h
  exact zero_ne_one h

end Cslib.CodingTheory.GMMDS
