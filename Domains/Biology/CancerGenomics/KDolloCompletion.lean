/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import MathlibExt.Combinatorics.BinaryMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Set.Card

/-!
# k-Dollo completions characterize k-Dollo phylogeny matrices

A binary mutation matrix `A ∈ {0, 1}^{n × m}` records whether cell `i` carries mutation `j`
(`A i j = true`). It is a **k-Dollo phylogeny matrix** (`IsKDolloPhylogenyMatrix`) when a finite
rooted tree with an all-zero root has exactly `n` leaves, labelled bijectively by the rows of `A`,
and labels every node by a vector of `{0, 1}^m` so that each mutation is gained (`0 → 1` along an
edge) on at most one edge and lost (`1 → 0`) on at most `k` edges (`KDolloPhylogeny`). For `k = 0`
this is the infinite-sites (perfect phylogeny) model.

A matrix `B ∈ {0, …, k + 1}^{n × m}` is a **k-completion** of `A` (`IsKCompletion`) when
`b_{i,j} = 1 ↔ a_{i,j} = 1` and `b_{i,j} ∈ {0, 2, …, k + 1} ↔ a_{i,j} = 0`; a state `s ≥ 2` marks a
cell that carries the `(s - 1)`-th loss of mutation `j`. With `I⁽¹⁾ = {1, …, k + 1}` and
`I⁽²⁾ = {2, …, k + 1}`, `B` is a **k-Dollo completion** (`IsKDolloCompletion`) when no three rows
and two columns of `B`, in some order, form one of the `3 × 2` matrices (rows separated by `;`)

* `(i₁ 0; 0 j₁; i₁' j₁')` with `i₁, i₁', j₁, j₁' ∈ I⁽¹⁾` (`forbiddenType₁`),
* `(i₁ j₁''; 0 j₂; i₁' j₂)` with `i₁, i₁' ∈ I⁽¹⁾`, `j₂ ∈ I⁽²⁾`, `j₁'' ∈ I⁽¹⁾ \ {j₂}`
  (`forbiddenType₂`),
* `(i₂ 0; i₁'' j₁; i₂ j₁')` with `i₂ ∈ I⁽²⁾`, `i₁'' ∈ I⁽¹⁾ \ {i₂}`, `j₁, j₁' ∈ I⁽¹⁾`
  (`forbiddenType₃`),
* `(i₂ j₁''; i₁'' j₂; i₂ j₂)` with `i₂, j₂ ∈ I⁽²⁾`, `i₁'' ∈ I⁽¹⁾ \ {i₂}`, `j₁'' ∈ I⁽¹⁾ \ {j₂}`
  (`forbiddenType₄`),

collected in `forbiddenPatterns k`.

## Main results

* `card_forbiddenPatterns`: there are exactly `(k + 1) ^ 4 + 2 k ^ 2 (k + 1) ^ 2 + k ^ 4` forbidden
  matrices, each counted with its rows and columns in the order written.
* `exists_forbidden_iff_fourGametes`: replace each column `j` of a matrix with entries at most
  `k + 1` by the `k + 1` binary columns `[b_{i,j} ≥ 1]` and `[b_{i,j} = s]`, `s = 2, …, k + 1`
  (`expansion`). The matrix has a forbidden submatrix exactly when two of these columns, with an
  all-zero normal row added (`withNormal`), show all four gametes `(0,0), (0,1), (1,0), (1,1)`.
* `IsKDolloPhylogenyMatrix.exists_isKDolloCompletion` (every k-Dollo phylogeny gives a k-Dollo
  completion) and `IsKDolloCompletion.isKDolloPhylogenyMatrix` (every k-Dollo completion gives a
  k-Dollo phylogeny), combined in `isKDolloPhylogenyMatrix_iff`: `A` is a k-Dollo phylogeny matrix
  if and only if it has a k-Dollo completion.
* `isKDolloPhylogenyMatrix_zero_iff` and
  `isKDolloPhylogenyMatrix_zero_iff_exists_isPerfectPhylogeny`: for `k = 0`, the four-gamete test
  on `A` with a normal row, and the unrooted binary perfect phylogenies of
  `Splits.IsPerfectPhylogeny` on the cells and the normal cell.

## Conventions

Cells and mutations are finite types `ι` and `μ` (the source's `n` rows and `m` columns), and
matrices are `Matrix ι μ Bool` and `Matrix ι μ ℕ`. Every mutation is a somatic mutation with root
state `0`: the source's germline columns (root state `1`, and condition (3) of its Definition 2) are
not part of the model. The root stands for the normal cell and is never a leaf, so the one-node
tree is a k-Dollo phylogeny of the matrix with no rows, which has the empty k-Dollo completion.

## References

* P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny
  inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023), 272,
  <https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497. Methods, "Characterization of
  constrained k-Dollo phylogenies": Definition 2 (k-completion), Definition 3 (k-Dollo completion
  and the count of forbidden submatrices) and Theorem 1, all credited there to El-Kebir (2018).
* M. El-Kebir, *SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and
  error*, Bioinformatics 34 (2018), i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.KDolloCompletion

open Finset
open Cslib.Bioinformatics.Phylogenetics

/-! ### States and forbidden submatrices -/

/-- **Carried mutation states of a k-completion**: `I⁽¹⁾ = {1, …, k + 1}`, the state `1` of a
present mutation and the `k` loss states `2, …, k + 1`. It has `k + 1` elements. -/
def gainedStates (k : ℕ) : Finset ℕ := Icc 1 (k + 1)

/-- **Loss states of a k-completion**: `I⁽²⁾ = {2, …, k + 1}`; state `s` marks a cell that carries
the `(s - 1)`-th loss of the mutation. It has `k` elements, none for `k = 0`. -/
def lossStates (k : ℕ) : Finset ℕ := Icc 2 (k + 1)

private theorem card_gainedStates (k : ℕ) : (gainedStates k).card = k + 1 := by
  simp [gainedStates]

private theorem card_lossStates (k : ℕ) : (lossStates k).card = k := by
  simp [lossStates]

private theorem lossStates_subset_gainedStates (k : ℕ) : lossStates k ⊆ gainedStates k := by
  intro s hs
  simp only [lossStates, gainedStates, mem_Icc] at hs ⊢
  omega

/-- **Pairs of a loss state and a different carried state**: the pairs `(s, s')` with
`s ∈ I⁽²⁾ = {2, …, k + 1}` and `s' ∈ I⁽¹⁾ \ {s}`, where `I⁽¹⁾ = {1, …, k + 1}`. There are `k ^ 2`
of them. -/
def lossOtherPairs (k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (lossStates k).sigma fun s => (gainedStates k).erase s

private theorem card_lossOtherPairs (k : ℕ) : (lossOtherPairs k).card = k * k := by
  rw [lossOtherPairs, card_sigma, sum_congr rfl fun s hs => card_erase_of_mem
    (lossStates_subset_gainedStates k hs), sum_const, card_lossStates, card_gainedStates,
    smul_eq_mul, Nat.add_sub_cancel]

private theorem mem_lossOtherPairs {k : ℕ} {x : Σ _ : ℕ, ℕ} :
    x ∈ lossOtherPairs k ↔ x.1 ∈ lossStates k ∧ x.2 ∈ gainedStates k ∧ x.2 ≠ x.1 := by
  simp [lossOtherPairs, and_comm]

/-- **First family of forbidden k-Dollo submatrices**: the `(k + 1) ^ 4` matrices
`(i₁ 0; 0 j₁; i₁' j₁')` (rows separated by `;`) with `i₁, i₁', j₁, j₁' ∈ I⁽¹⁾ = {1, …, k + 1}`. For
`k = 0` it is the single matrix `(1 0; 0 1; 1 1)` of the binary three-gamete obstruction. -/
def forbiddenType₁ (k : ℕ) : Finset (Matrix (Fin 3) (Fin 2) ℕ) :=
  (gainedStates k ×ˢ gainedStates k ×ˢ gainedStates k ×ˢ gainedStates k).image
    fun x => !![x.1, 0; 0, x.2.2.1; x.2.1, x.2.2.2]

/-- **Second family of forbidden k-Dollo submatrices**: the `k ^ 2 (k + 1) ^ 2` matrices
`(i₁ j₁''; 0 j₂; i₁' j₂)` (rows separated by `;`) with `i₁, i₁' ∈ I⁽¹⁾ = {1, …, k + 1}`,
`j₂ ∈ I⁽²⁾ = {2, …, k + 1}` and `j₁'' ∈ I⁽¹⁾ \ {j₂}`. It is empty for `k = 0`. -/
def forbiddenType₂ (k : ℕ) : Finset (Matrix (Fin 3) (Fin 2) ℕ) :=
  (gainedStates k ×ˢ gainedStates k ×ˢ lossOtherPairs k).image
    fun x => !![x.1, x.2.2.2; 0, x.2.2.1; x.2.1, x.2.2.1]

/-- **Third family of forbidden k-Dollo submatrices**: the `k ^ 2 (k + 1) ^ 2` matrices
`(i₂ 0; i₁'' j₁; i₂ j₁')` (rows separated by `;`) with `i₂ ∈ I⁽²⁾ = {2, …, k + 1}`,
`i₁'' ∈ I⁽¹⁾ \ {i₂}` and `j₁, j₁' ∈ I⁽¹⁾ = {1, …, k + 1}`. It is empty for `k = 0`. -/
def forbiddenType₃ (k : ℕ) : Finset (Matrix (Fin 3) (Fin 2) ℕ) :=
  (lossOtherPairs k ×ˢ gainedStates k ×ˢ gainedStates k).image
    fun x => !![x.1.1, 0; x.1.2, x.2.1; x.1.1, x.2.2]

/-- **Fourth family of forbidden k-Dollo submatrices**: the `k ^ 4` matrices
`(i₂ j₁''; i₁'' j₂; i₂ j₂)` (rows separated by `;`) with `i₂, j₂ ∈ I⁽²⁾ = {2, …, k + 1}`,
`i₁'' ∈ I⁽¹⁾ \ {i₂}` and `j₁'' ∈ I⁽¹⁾ \ {j₂}`, where `I⁽¹⁾ = {1, …, k + 1}`. It is empty for
`k = 0`. -/
def forbiddenType₄ (k : ℕ) : Finset (Matrix (Fin 3) (Fin 2) ℕ) :=
  (lossOtherPairs k ×ˢ lossOtherPairs k).image
    fun x => !![x.1.1, x.2.2; x.1.2, x.2.1; x.1.1, x.2.1]

/-- **Forbidden k-Dollo submatrices**: the `3 × 2` matrices of the four families
`(i₁ 0; 0 j₁; i₁' j₁')`, `(i₁ j₁''; 0 j₂; i₁' j₂)`, `(i₂ 0; i₁'' j₁; i₂ j₁')` and
`(i₂ j₁''; i₁'' j₂; i₂ j₂)` (rows separated by `;`), with `i₁, i₁', j₁, j₁' ∈ I⁽¹⁾ = {1, …, k + 1}`,
`i₂, j₂ ∈ I⁽²⁾ = {2, …, k + 1}`, `i₁'' ∈ I⁽¹⁾ \ {i₂}` and `j₁'' ∈ I⁽¹⁾ \ {j₂}`. Each matrix has
its rows and columns in the order written; the four families are pairwise disjoint.

Source: P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny
inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272,
<https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Methods, section "Characterization
of constrained k-Dollo phylogenies", Definition 3, which credits the definition to M. El-Kebir,
*SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and error*,
Bioinformatics 34 (2018) i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>. -/
def forbiddenPatterns (k : ℕ) : Finset (Matrix (Fin 3) (Fin 2) ℕ) :=
  forbiddenType₁ k ∪ forbiddenType₂ k ∪ forbiddenType₃ k ∪ forbiddenType₄ k

section Entries

variable {k : ℕ} {M : Matrix (Fin 3) (Fin 2) ℕ}

private theorem mem_forbiddenType₁ : M ∈ forbiddenType₁ k ↔
    M 0 0 ∈ gainedStates k ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 ∈ gainedStates k ∧
      M 2 0 ∈ gainedStates k ∧ M 2 1 ∈ gainedStates k := by
  constructor
  · intro hM
    simp only [forbiddenType₁, mem_image, mem_product] at hM
    obtain ⟨⟨a, b, c, d⟩, ⟨ha, hb, hc, hd⟩, rfl⟩ := hM
    simp [ha, hb, hc, hd]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine mem_image.mpr ⟨(M 0 0, M 2 0, M 1 1, M 2 1), by simp [h1, h4, h5, h6], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2, h3]

private theorem mem_forbiddenType₂ : M ∈ forbiddenType₂ k ↔
    M 0 0 ∈ gainedStates k ∧ M 0 1 ∈ gainedStates k ∧ M 0 1 ≠ M 1 1 ∧ M 1 0 = 0 ∧
      M 1 1 ∈ lossStates k ∧ M 2 0 ∈ gainedStates k ∧ M 2 1 = M 1 1 := by
  constructor
  · intro hM
    simp only [forbiddenType₂, mem_image, mem_product, mem_lossOtherPairs] at hM
    obtain ⟨⟨a, b, ⟨c, d⟩⟩, ⟨ha, hb, hc, hd, hdc⟩, rfl⟩ := hM
    simp [ha, hb, hc, hd, hdc]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine mem_image.mpr ⟨(M 0 0, M 2 0, ⟨M 1 1, M 0 1⟩),
      by simp [mem_lossOtherPairs, h1, h2, h3, h5, h6], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h4, h7]

private theorem mem_forbiddenType₃ : M ∈ forbiddenType₃ k ↔
    M 0 0 ∈ lossStates k ∧ M 0 1 = 0 ∧ M 1 0 ∈ gainedStates k ∧ M 1 0 ≠ M 0 0 ∧
      M 1 1 ∈ gainedStates k ∧ M 2 0 = M 0 0 ∧ M 2 1 ∈ gainedStates k := by
  constructor
  · intro hM
    simp only [forbiddenType₃, mem_image, mem_product, mem_lossOtherPairs] at hM
    obtain ⟨⟨⟨a, b⟩, c, d⟩, ⟨⟨ha, hb, hba⟩, hc, hd⟩, rfl⟩ := hM
    simp [ha, hb, hc, hd, hba]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine mem_image.mpr ⟨(⟨M 0 0, M 1 0⟩, M 1 1, M 2 1),
      by simp [mem_lossOtherPairs, h1, h3, h4, h5, h7], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2, h6]

private theorem mem_forbiddenType₄ : M ∈ forbiddenType₄ k ↔
    M 0 0 ∈ lossStates k ∧ M 0 1 ∈ gainedStates k ∧ M 0 1 ≠ M 1 1 ∧ M 1 0 ∈ gainedStates k ∧
      M 1 0 ≠ M 0 0 ∧ M 1 1 ∈ lossStates k ∧ M 2 0 = M 0 0 ∧ M 2 1 = M 1 1 := by
  constructor
  · intro hM
    simp only [forbiddenType₄, mem_image, mem_product, mem_lossOtherPairs] at hM
    obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨⟨ha, hb, hba⟩, hc, hd, hdc⟩, rfl⟩ := hM
    simp [ha, hb, hc, hd, hba, hdc]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    refine mem_image.mpr ⟨(⟨M 0 0, M 1 0⟩, ⟨M 1 1, M 0 1⟩),
      by simp [mem_lossOtherPairs, h1, h2, h3, h4, h5, h6], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h7, h8]

/-- **Entrywise test for forbidden k-Dollo submatrices**: a `3 × 2` matrix `M` of natural numbers,
with rows `0, 1, 2` and columns `0, 1`, is forbidden exactly when its entries satisfy the conditions
of one of the four families, with `I⁽¹⁾ = {1, …, k + 1}` and `I⁽²⁾ = {2, …, k + 1}`. -/
theorem mem_forbiddenPatterns : M ∈ forbiddenPatterns k ↔
    (M 0 0 ∈ gainedStates k ∧ M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 ∈ gainedStates k ∧
      M 2 0 ∈ gainedStates k ∧ M 2 1 ∈ gainedStates k) ∨
    (M 0 0 ∈ gainedStates k ∧ M 0 1 ∈ gainedStates k ∧ M 0 1 ≠ M 1 1 ∧ M 1 0 = 0 ∧
      M 1 1 ∈ lossStates k ∧ M 2 0 ∈ gainedStates k ∧ M 2 1 = M 1 1) ∨
    (M 0 0 ∈ lossStates k ∧ M 0 1 = 0 ∧ M 1 0 ∈ gainedStates k ∧ M 1 0 ≠ M 0 0 ∧
      M 1 1 ∈ gainedStates k ∧ M 2 0 = M 0 0 ∧ M 2 1 ∈ gainedStates k) ∨
    (M 0 0 ∈ lossStates k ∧ M 0 1 ∈ gainedStates k ∧ M 0 1 ≠ M 1 1 ∧ M 1 0 ∈ gainedStates k ∧
      M 1 0 ≠ M 0 0 ∧ M 1 1 ∈ lossStates k ∧ M 2 0 = M 0 0 ∧ M 2 1 = M 1 1) := by
  simp only [forbiddenPatterns, mem_union, mem_forbiddenType₁, mem_forbiddenType₂,
    mem_forbiddenType₃, mem_forbiddenType₄, or_assoc]

end Entries

private theorem matrix_entries {a b c d e f a' b' c' d' e' f' : ℕ}
    (h : !![a, b; c, d; e, f] = !![a', b'; c', d'; e', f']) :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' := by
  exact ⟨by simpa using congrFun (congrFun h 0) 0, by simpa using congrFun (congrFun h 0) 1,
    by simpa using congrFun (congrFun h 1) 0, by simpa using congrFun (congrFun h 1) 1,
    by simpa using congrFun (congrFun h 2) 0, by simpa using congrFun (congrFun h 2) 1⟩

/-- **Number of forbidden k-Dollo submatrices**: for every `k ≥ 0` there are exactly
`(k + 1) ^ 4 + 2 k ^ 2 (k + 1) ^ 2 + k ^ 4` forbidden `3 × 2` matrices, each counted with its rows
and columns in the order written: `(k + 1) ^ 4`, `k ^ 2 (k + 1) ^ 2`, `k ^ 2 (k + 1) ^ 2` and
`k ^ 4` in the four pairwise disjoint families. This is `1` for `k = 0` and `25` for `k = 1`.

Source: P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny
inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272,
<https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Methods, section "Characterization
of constrained k-Dollo phylogenies", the count stated after Definition 3, which credits the
definition to M. El-Kebir, *SPhyR: tumor phylogeny estimation from single-cell sequencing data under
loss and error*, Bioinformatics 34 (2018) i671–i679,
<https://doi.org/10.1093/bioinformatics/bty589>. -/
theorem card_forbiddenPatterns (k : ℕ) :
    (forbiddenPatterns k).card = (k + 1) ^ 4 + 2 * k ^ 2 * (k + 1) ^ 2 + k ^ 4 := by
  have c₁ : (forbiddenType₁ k).card = (k + 1) ^ 4 := by
    rw [forbiddenType₁, card_image_of_injective]
    · simp only [card_product, card_gainedStates]
      ring
    · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
      obtain ⟨h1, -, -, h4, h5, h6⟩ := matrix_entries h
      simp_all
  have c₂ : (forbiddenType₂ k).card = k ^ 2 * (k + 1) ^ 2 := by
    rw [forbiddenType₂, card_image_of_injective]
    · simp only [card_product, card_gainedStates, card_lossOtherPairs]
      ring
    · rintro ⟨a, b, ⟨c, d⟩⟩ ⟨a', b', ⟨c', d'⟩⟩ h
      obtain ⟨h1, h2, -, h4, h5, -⟩ := matrix_entries h
      simp_all
  have c₃ : (forbiddenType₃ k).card = k ^ 2 * (k + 1) ^ 2 := by
    rw [forbiddenType₃, card_image_of_injective]
    · simp only [card_product, card_gainedStates, card_lossOtherPairs]
      ring
    · rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
      obtain ⟨h1, -, h3, h4, -, h6⟩ := matrix_entries h
      simp_all
  have c₄ : (forbiddenType₄ k).card = k ^ 4 := by
    rw [forbiddenType₄, card_image_of_injective]
    · simp only [card_product, card_lossOtherPairs]
      ring
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
      obtain ⟨h1, h2, h3, h4, -, -⟩ := matrix_entries h
      simp_all
  have d₁₂ : Disjoint (forbiddenType₁ k) (forbiddenType₂ k) := by
    rw [disjoint_left]
    intro M h₁ h₂
    rw [mem_forbiddenType₁] at h₁
    rw [mem_forbiddenType₂] at h₂
    simp only [gainedStates, lossStates, mem_Icc] at h₁ h₂
    omega
  have d₁₃ : Disjoint (forbiddenType₁ k ∪ forbiddenType₂ k) (forbiddenType₃ k) := by
    rw [disjoint_left]
    intro M h₁ h₃
    rw [mem_union, mem_forbiddenType₁, mem_forbiddenType₂] at h₁
    rw [mem_forbiddenType₃] at h₃
    simp only [gainedStates, lossStates, mem_Icc] at h₁ h₃
    omega
  have d₁₄ : Disjoint (forbiddenType₁ k ∪ forbiddenType₂ k ∪ forbiddenType₃ k)
      (forbiddenType₄ k) := by
    rw [disjoint_left]
    intro M h₁ h₄
    rw [mem_union, mem_union, mem_forbiddenType₁, mem_forbiddenType₂, mem_forbiddenType₃] at h₁
    rw [mem_forbiddenType₄] at h₄
    simp only [gainedStates, lossStates, mem_Icc] at h₁ h₄
    omega
  rw [forbiddenPatterns, card_union_of_disjoint d₁₄, card_union_of_disjoint d₁₃,
    card_union_of_disjoint d₁₂, c₁, c₂, c₃, c₄]
  ring

/-! ### Completions and the binary expansion -/

section Completion

variable {ι μ : Type}

/-- **k-completion of a binary mutation matrix**: `B` has entries in `{0, …, k + 1}`, with
`b_{i,j} = 1 ↔ a_{i,j} = 1` and `b_{i,j} ∈ {0, 2, …, k + 1} ↔ a_{i,j} = 0`. A state `s ≥ 2` marks a
cell that carries the `(s - 1)`-th loss of the mutation.

Source: P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny
inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272,
<https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Methods, section "Characterization
of constrained k-Dollo phylogenies", Definition 2, conditions (1) and (2); its condition (3), on
germline mutations, lies outside this model of somatic mutations. The source credits the definition
to M. El-Kebir, *SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and
error*, Bioinformatics 34 (2018) i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>. -/
def IsKCompletion (k : ℕ) (A : Matrix ι μ Bool) (B : Matrix ι μ ℕ) : Prop :=
  ∀ i j, B i j ≤ k + 1 ∧ (B i j = 1 ↔ A i j = true) ∧
    (B i j ∈ insert 0 (lossStates k) ↔ A i j = false)

/-- **Two-clause form of a k-completion**: `B` is a k-completion of `A` exactly when every entry is
at most `k + 1` and `b_{i,j} = 1 ↔ a_{i,j} = 1`; the clause for the zero entries of `A` follows. -/
theorem isKCompletion_iff {k : ℕ} {A : Matrix ι μ Bool} {B : Matrix ι μ ℕ} :
    IsKCompletion k A B ↔ ∀ i j, B i j ≤ k + 1 ∧ (B i j = 1 ↔ A i j = true) := by
  refine forall₂_congr fun i j => ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂, ?_⟩⟩
  cases hA : A i j <;> simp only [hA] at h₂ <;> simp [lossStates] at h₂ ⊢ <;> omega

/-- **k-Dollo completion of a binary mutation matrix**: a k-completion `B` of `A` with no forbidden
`3 × 2` submatrix: for all maps `r : Fin 3 → ι` and `c : Fin 2 → μ`, the matrix
`(b_{r a, c b})` is not in `forbiddenPatterns k`. The maps range over every choice of three rows
and two columns in every order; the rows and columns of a forbidden submatrix are automatically
distinct (`injective_of_submatrix_mem_forbiddenPatterns`).

Source: P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny
inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272,
<https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Methods, section "Characterization
of constrained k-Dollo phylogenies", Definition 3, which credits the definition to M. El-Kebir,
*SPhyR: tumor phylogeny estimation from single-cell sequencing data under loss and error*,
Bioinformatics 34 (2018) i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>. -/
def IsKDolloCompletion (k : ℕ) (A : Matrix ι μ Bool) (B : Matrix ι μ ℕ) : Prop :=
  IsKCompletion k A B ∧ ∀ (r : Fin 3 → ι) (c : Fin 2 → μ), B.submatrix r c ∉ forbiddenPatterns k

/-- **Binary expansion of a k-completion**: the binary matrix with columns `(j, t)`,
`t ∈ {0, …, k}`, where column `(j, 0)` is the indicator `[b_{i,j} ≥ 1]` (that is, `b_{i,j} ∈ I⁽¹⁾`
when `b_{i,j} ≤ k + 1`) and column `(j, t)` for `t ≥ 1` is the indicator `[b_{i,j} = t + 1]` of the
loss state `t + 1`. -/
def expansion (k : ℕ) (B : Matrix ι μ ℕ) : Matrix ι (μ × Fin (k + 1)) Bool :=
  fun i p => if p.2 = 0 then decide (1 ≤ B i p.1) else decide (B i p.1 = (p.2 : ℕ) + 1)

/-- **Binary matrix with a normal row**: the rows `some i` are the rows of `M`, and the extra row
`none`, the normal cell at the root of a tumour phylogeny, is all zero. -/
def withNormal {κ : Type} (M : Matrix ι κ Bool) : Option ι → κ → Bool :=
  fun o p => o.elim false fun i => M i p

/-- **Normal row of a matrix with a normal row**: the row `none` of `withNormal M` is all
zero. -/
@[simp]
theorem withNormal_none {κ : Type} (M : Matrix ι κ Bool) (p : κ) : withNormal M none p = false :=
  rfl

/-- **Cell rows of a matrix with a normal row**: the row `some i` of `withNormal M` is the row `i`
of `M`. -/
@[simp]
theorem withNormal_some {κ : Type} (M : Matrix ι κ Bool) (i : ι) (p : κ) :
    withNormal M (some i) p = M i p :=
  rfl

-- The column support `Matrix.colSupport M p`, under this module's name.
/-- **Cells of a binary column**: the cells `i` with `M i p = true`. -/
def colSet [Fintype ι] {κ : Type} (M : Matrix ι κ Bool) (p : κ) : Finset ι :=
  M.colSupport p

/-- **Four gametes with a normal row**: two columns of `withNormal M` show all four gametes
`(0,0), (0,1), (1,0), (1,1)` exactly when cells of `M` show `(1,0)`, `(0,1)` and `(1,1)` in these
columns; the all-zero normal row supplies `(0,0)`. -/
theorem fourGametes_withNormal_iff {κ : Type} (M : Matrix ι κ Bool) (p q : κ) :
    Splits.FourGametes (withNormal M · p) (withNormal M · q) ↔
      (∃ x, M x p = true ∧ M x q = false) ∧ (∃ x, M x p = false ∧ M x q = true) ∧
        ∃ x, M x p = true ∧ M x q = true := by
  constructor
  · intro h
    obtain ⟨o₁, h₁, h₁'⟩ := h true false
    obtain ⟨o₂, h₂, h₂'⟩ := h false true
    obtain ⟨o₃, h₃, h₃'⟩ := h true true
    cases o₁ with
    | none => simp at h₁
    | some x =>
      cases o₂ with
      | none => simp at h₂'
      | some y =>
        cases o₃ with
        | none => simp at h₃
        | some z => exact ⟨⟨x, h₁, h₁'⟩, ⟨y, h₂, h₂'⟩, ⟨z, h₃, h₃'⟩⟩
  · rintro ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ b c
    cases b <;> cases c
    · exact ⟨none, rfl, rfl⟩
    · exact ⟨some y, hy, hy'⟩
    · exact ⟨some x, hx, hx'⟩
    · exact ⟨some z, hz, hz'⟩

private theorem charSplit_withNormal [Fintype ι] {κ : Type} (M : Matrix ι κ Bool) (p : κ) :
    Splits.charSplit (withNormal M · p) = (colSet M p).map Function.Embedding.some := by
  ext o
  cases o <;> simp [Splits.charSplit, colSet]

/-- **Four-gamete test with a normal row**: over finitely many cells, two columns `p`, `q` of
`withNormal M` do not show all four gametes exactly when their cell sets are nested or disjoint:
`S_p ⊆ S_q`, `S_q ⊆ S_p` or `S_p ∩ S_q = ∅`, where `S_p = {i | M i p = 1}`. -/
theorem not_fourGametes_withNormal_iff [Fintype ι] {κ : Type} (M : Matrix ι κ Bool) (p q : κ) :
    ¬ Splits.FourGametes (withNormal M · p) (withNormal M · q) ↔
      colSet M p ⊆ colSet M q ∨ colSet M q ⊆ colSet M p ∨ Disjoint (colSet M p) (colSet M q) := by
  classical
  have hn (r : κ) : none ∉ Splits.charSplit (withNormal M · r) := by
    simp [charSplit_withNormal]
  rw [← Splits.compatible_iff_not_fourGametes,
    Splits.compatible_iff_nested_or_disjoint (hn p) (hn q)]
  simp only [charSplit_withNormal, map_subset_map, disjoint_map]

variable {k : ℕ} {B : Matrix ι μ ℕ}

/-- **Carried-state column of the binary expansion**: the column `(j, 0)` is the indicator
`[b_{i,j} ≥ 1]`. -/
theorem expansion_zero (i : ι) (j : μ) : expansion k B i (j, 0) = decide (1 ≤ B i j) := by
  simp [expansion]

/-- **Loss-state columns of the binary expansion**: for `t ≠ 0`, the column `(j, t)` is the
indicator `[b_{i,j} = t + 1]` of the loss state `t + 1`. -/
theorem expansion_of_ne_zero (i : ι) (j : μ) {t : Fin (k + 1)} (ht : t ≠ 0) :
    expansion k B i (j, t) = decide (B i j = (t : ℕ) + 1) := by
  simp [expansion, ht]

/-- The column index `s - 1` of a loss state `s`. -/
private def lossColumn (k s : ℕ) (hs : s ∈ lossStates k) : Fin (k + 1) :=
  ⟨s - 1, by simp only [lossStates, mem_Icc] at hs; omega⟩

private theorem expansion_lossColumn (i : ι) (j : μ) {s : ℕ} (hs : s ∈ lossStates k) :
    expansion k B i (j, lossColumn k s hs) = decide (B i j = s) := by
  have h2 : 2 ≤ s := (mem_Icc.mp hs).1
  rw [expansion_of_ne_zero]
  · simp only [lossColumn]
    congr 2
    omega
  · simp only [lossColumn, ne_eq, Fin.ext_iff, Fin.val_zero]
    omega

/-- **Forbidden submatrices are four-gamete pairs of the binary expansion**: if every entry of `B`
is at most `k + 1`, then some three rows and two columns of `B` form a forbidden `3 × 2` submatrix
exactly when two columns of the binary expansion of `B`, with an all-zero normal row added, show
all four gametes `(0,0), (0,1), (1,0), (1,1)`. -/
theorem exists_forbidden_iff_fourGametes (hB : ∀ i j, B i j ≤ k + 1) :
    (∃ (r : Fin 3 → ι) (c : Fin 2 → μ), B.submatrix r c ∈ forbiddenPatterns k) ↔
      ∃ p q, Splits.FourGametes (withNormal (expansion k B) · p)
        (withNormal (expansion k B) · q) := by
  constructor
  · rintro ⟨r, c, h⟩
    rw [mem_forbiddenPatterns] at h
    simp only [Matrix.submatrix_apply] at h
    rcases h with h | h | h | h
    · refine ⟨(c 0, 0), (c 1, 0), ?_⟩
      rw [fourGametes_withNormal_iff]
      simp only [expansion_zero, gainedStates, mem_Icc] at h ⊢
      refine ⟨⟨r 0, ?_, ?_⟩, ⟨r 1, ?_, ?_⟩, ⟨r 2, ?_, ?_⟩⟩ <;> simp <;> omega
    · refine ⟨(c 0, 0), (c 1, lossColumn k _ h.2.2.2.2.1), ?_⟩
      rw [fourGametes_withNormal_iff]
      simp only [expansion_zero, expansion_lossColumn] at h ⊢
      simp only [gainedStates, lossStates, mem_Icc] at h
      refine ⟨⟨r 0, ?_, ?_⟩, ⟨r 1, ?_, ?_⟩, ⟨r 2, ?_, ?_⟩⟩ <;> simp <;> omega
    · refine ⟨(c 0, lossColumn k _ h.1), (c 1, 0), ?_⟩
      rw [fourGametes_withNormal_iff]
      simp only [expansion_zero, expansion_lossColumn] at h ⊢
      simp only [gainedStates, lossStates, mem_Icc] at h
      refine ⟨⟨r 0, ?_, ?_⟩, ⟨r 1, ?_, ?_⟩, ⟨r 2, ?_, ?_⟩⟩ <;> simp <;> omega
    · refine ⟨(c 0, lossColumn k _ h.1), (c 1, lossColumn k _ h.2.2.2.2.2.1), ?_⟩
      rw [fourGametes_withNormal_iff]
      simp only [expansion_lossColumn] at h ⊢
      simp only [gainedStates, lossStates, mem_Icc] at h
      refine ⟨⟨r 0, ?_, ?_⟩, ⟨r 1, ?_, ?_⟩, ⟨r 2, ?_, ?_⟩⟩ <;> simp <;> omega
  · rintro ⟨⟨j, t⟩, ⟨j', t'⟩, h⟩
    rw [fourGametes_withNormal_iff] at h
    obtain ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩ := h
    refine ⟨![x, y, z], ![j, j'], ?_⟩
    rw [mem_forbiddenPatterns]
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, gainedStates, lossStates, mem_Icc]
    have := hB x j
    have := hB x j'
    have := hB y j
    have := hB y j'
    have := hB z j
    have := hB z j'
    by_cases h₀ : t = 0 <;> by_cases h₀' : t' = 0
    · simp only [h₀, h₀', expansion_zero, decide_eq_true_eq, decide_eq_false_iff_not,
        not_le] at hx hx' hy hy' hz hz'
      omega
    · simp only [h₀, expansion_zero, expansion_of_ne_zero _ _ h₀', decide_eq_true_eq,
        decide_eq_false_iff_not, not_le] at hx hx' hy hy' hz hz'
      have := Fin.val_ne_zero_iff.mpr h₀'
      omega
    · simp only [h₀', expansion_zero, expansion_of_ne_zero _ _ h₀, decide_eq_true_eq,
        decide_eq_false_iff_not, not_le] at hx hx' hy hy' hz hz'
      have := Fin.val_ne_zero_iff.mpr h₀
      omega
    · simp only [expansion_of_ne_zero _ _ h₀, expansion_of_ne_zero _ _ h₀', decide_eq_true_eq,
        decide_eq_false_iff_not] at hx hx' hy hy' hz hz'
      have := Fin.val_ne_zero_iff.mpr h₀
      have := Fin.val_ne_zero_iff.mpr h₀'
      omega

/-- **k-Dollo completions by the four-gamete test**: a k-completion `B` of `A` is a k-Dollo
completion exactly when no two columns of its binary expansion, with an all-zero normal row added,
show all four gametes `(0,0), (0,1), (1,0), (1,1)`. -/
theorem isKDolloCompletion_iff_not_fourGametes {A : Matrix ι μ Bool} (hB : IsKCompletion k A B) :
    IsKDolloCompletion k A B ↔ ∀ p q, ¬ Splits.FourGametes (withNormal (expansion k B) · p)
      (withNormal (expansion k B) · q) := by
  have key := exists_forbidden_iff_fourGametes fun i j => (hB i j).1
  simp only [IsKDolloCompletion, hB, true_and]
  constructor
  · intro h p q hpq
    obtain ⟨r, c, hrc⟩ := key.mpr ⟨p, q, hpq⟩
    exact h r c hrc
  · intro h r c hrc
    obtain ⟨p, q, hpq⟩ := key.mp ⟨r, c, hrc⟩
    exact h p q hpq

end Completion

/-! ### Rooted trees -/

/-- **Rooted tree given by parent pointers**: a root, a parent map with the convention that the
root is its own parent, and a rank in `ℕ` that strictly decreases from every non-root node to its
parent, so that following parents from any node reaches the root and no cycle occurs. The edges are
the pairs `(parent v, v)` with `v ≠ root`. -/
structure RootedTree (V : Type) where
  /-- The root. -/
  root : V
  /-- The parent of each node; the root is its own parent and has no parent edge. -/
  parent : V → V
  parent_root : parent root = root
  exists_rank : ∃ rank : V → ℕ, ∀ v, v ≠ root → rank (parent v) < rank v

namespace RootedTree

variable {V : Type} (T : RootedTree V)

/-- **Leaf of a rooted tree**: a node other than the root that is the parent of no node other than
the root. By this convention the root is never a leaf, even when it is the only node. -/
def IsLeaf (v : V) : Prop :=
  v ≠ T.root ∧ ∀ w, w ≠ T.root → T.parent w ≠ v

/-- **Ancestor of a node in a rooted tree**: `u` is reached from `v` by following parents
`t ≥ 0` times; every node is its own ancestor. -/
def IsAncestor (u v : V) : Prop :=
  ∃ t, T.parent^[t] v = u

private theorem isAncestor_refl (v : V) : T.IsAncestor v v :=
  ⟨0, rfl⟩

private theorem isAncestor_parent (v : V) : T.IsAncestor (T.parent v) v :=
  ⟨1, rfl⟩

variable {T} in
private theorem IsAncestor.trans {u v w : V} (h₁ : T.IsAncestor u v) (h₂ : T.IsAncestor v w) :
    T.IsAncestor u w := by
  obtain ⟨s, rfl⟩ := h₁
  obtain ⟨t, rfl⟩ := h₂
  exact ⟨s + t, Function.iterate_add_apply _ _ _ _⟩

private theorem isAncestor_iff {u v : V} :
    T.IsAncestor u v ↔ u = v ∨ T.IsAncestor u (T.parent v) := by
  constructor
  · rintro ⟨t, rfl⟩
    cases t with
    | zero => exact Or.inl rfl
    | succ t => exact Or.inr ⟨t, (Function.iterate_succ_apply _ _ _).symm⟩
  · rintro (rfl | h)
    · exact T.isAncestor_refl _
    · exact h.trans (T.isAncestor_parent v)

private theorem isAncestor_root {u : V} : T.IsAncestor u T.root ↔ u = T.root :=
  ⟨fun ⟨t, h⟩ => h.symm.trans (Function.iterate_fixed T.parent_root t),
    fun h => h ▸ T.isAncestor_refl _⟩

private theorem induction {P : V → Prop} (h_root : P T.root)
    (h_step : ∀ v, v ≠ T.root → P (T.parent v) → P v) (v : V) : P v := by
  obtain ⟨rank, hrank⟩ := T.exists_rank
  suffices ∀ n, ∀ v, rank v = n → P v from this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    by_cases hr : v = T.root
    · exact hr ▸ h_root
    · exact h_step v hr (ih _ (hv ▸ hrank v hr) _ rfl)

private theorem not_isAncestor_parent {v : V} (hv : v ≠ T.root) :
    ¬ T.IsAncestor v (T.parent v) := by
  rintro ⟨t, ht⟩
  obtain ⟨rank, hrank⟩ := T.exists_rank
  have key : ∀ t x, rank (T.parent^[t] x) ≤ rank x := by
    intro t
    induction t with
    | zero => exact fun _ => le_rfl
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply]
      refine (ih _).trans ?_
      by_cases hx : x = T.root
      · rw [hx, T.parent_root]
      · exact (hrank x hx).le
  have h := key t (T.parent v)
  rw [ht] at h
  exact absurd (hrank v hv) (not_lt.mpr h)

private theorem isAncestor_total {u w v : V} (hu : T.IsAncestor u v) (hw : T.IsAncestor w v) :
    T.IsAncestor u w ∨ T.IsAncestor w u := by
  obtain ⟨s, rfl⟩ := hu
  obtain ⟨t, rfl⟩ := hw
  rcases le_total s t with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Or.inr ⟨d, by rw [← Function.iterate_add_apply, Nat.add_comm]⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Or.inl ⟨d, by rw [← Function.iterate_add_apply, Nat.add_comm]⟩

end RootedTree

/-! ### k-Dollo phylogenies -/

section Phylogeny

variable {ι μ : Type}

/-- **k-Dollo phylogeny of a binary mutation matrix**: on a finite node type `V`, a rooted tree
whose nodes carry labels `label v ∈ {0, 1}^μ` such that

* the root, the normal cell, has the all-zero label (every mutation is somatic);
* `leaf : ι → V` is injective and its image is exactly the set of leaves, so each leaf stands for
  one cell, and the leaf of cell `i` is labelled by the row `i` of `A`;
* for every mutation `j`, at most one edge `(parent v, v)` gains `j` (`label (parent v) j = 0` and
  `label v j = 1`), and at most `k` edges lose `j` (`label (parent v) j = 1` and `label v j = 0`).

For `k = 0` no mutation is lost: this is a rooted perfect phylogeny (infinite-sites model).

Source: P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny
inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272,
<https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Results, section "Constrained
k-Dollo model": the k-Dollo model and Definition 1 (root label, at most one gain and at most `k`
losses per mutation) with every cell in its own copy-number clone, which the source notes is the
k-Dollo model, and the labelling of the `n` leaves by the rows of the matrix stated after Definition
1; the k-Dollo model of M. El-Kebir, *SPhyR: tumor phylogeny estimation from single-cell sequencing
data under loss and error*, Bioinformatics 34 (2018) i671–i679,
<https://doi.org/10.1093/bioinformatics/bty589>. That the root is never a leaf is a convention of
this model. -/
structure KDolloPhylogeny (k : ℕ) (A : Matrix ι μ Bool) (V : Type) [Finite V]
    extends RootedTree V where
  /-- The mutations each node carries. -/
  label : V → μ → Bool
  label_root : ∀ j, label root j = false
  /-- The leaf of each cell. -/
  leaf : ι → V
  leaf_injective : Function.Injective leaf
  isLeaf_iff : ∀ v, toRootedTree.IsLeaf v ↔ ∃ i, leaf i = v
  label_leaf : ∀ i, label (leaf i) = A i
  gains_subsingleton : ∀ j,
    {v | v ≠ root ∧ label (parent v) j = false ∧ label v j = true}.Subsingleton
  losses_ncard_le : ∀ j,
    {v | v ≠ root ∧ label (parent v) j = true ∧ label v j = false}.ncard ≤ k

/-- **k-Dollo phylogeny matrix**: the binary mutation matrix `A` has a k-Dollo phylogeny on some
finite node type: a rooted tree with an all-zero root whose leaves are labelled bijectively by the
rows of `A`, in which every mutation is gained on at most one edge and lost on at most `k`
edges.

Source: P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny
inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272,
<https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Results, section "Constrained
k-Dollo model", the phylogeny matrix stated after Definition 1, with every cell in its own
copy-number clone; the k-Dollo model of M. El-Kebir, *SPhyR: tumor phylogeny estimation from
single-cell sequencing data under loss and error*, Bioinformatics 34 (2018) i671–i679,
<https://doi.org/10.1093/bioinformatics/bty589>. -/
def IsKDolloPhylogenyMatrix (k : ℕ) (A : Matrix ι μ Bool) : Prop :=
  ∃ (V : Type) (_ : Finite V), Nonempty (KDolloPhylogeny k A V)

namespace KDolloPhylogeny

variable {k : ℕ} {A : Matrix ι μ Bool} {V : Type} [Finite V] (T : KDolloPhylogeny k A V)

/-- The lower ends of the edges that gain mutation `j`. -/
private def gains (j : μ) : Set V :=
  {v | v ≠ T.root ∧ T.label (T.parent v) j = false ∧ T.label v j = true}

/-- The lower ends of the edges that lose mutation `j`. -/
private def losses (j : μ) : Set V :=
  {v | v ≠ T.root ∧ T.label (T.parent v) j = true ∧ T.label v j = false}

private theorem exists_gain_isAncestor (j : μ) :
    ∀ v, T.label v j = true → ∃ g ∈ T.gains j, T.IsAncestor g v := by
  refine T.induction (by simp [T.label_root]) fun v hv ih hl => ?_
  cases hp : T.label (T.parent v) j
  · exact ⟨v, ⟨hv, hp, hl⟩, T.isAncestor_refl v⟩
  · obtain ⟨g, hg, hgv⟩ := ih hp
    exact ⟨g, hg, hgv.trans (T.isAncestor_parent v)⟩

private theorem label_of_between {j : μ} {g : V} (hg : g ∈ T.gains j) :
    ∀ v, T.label v j = true → ∀ u, T.IsAncestor u v → T.IsAncestor g u → T.label u j = true := by
  refine T.induction (by simp [T.label_root]) fun v hv ih hl u huv hgu => ?_
  rcases T.isAncestor_iff.mp huv with rfl | hup
  · exact hl
  · cases hp : T.label (T.parent v) j
    · have hvg : v = g := T.gains_subsingleton j ⟨hv, hp, hl⟩ hg
      subst hvg
      exact absurd ((hgu.trans hup)) (T.not_isAncestor_parent hv)
    · exact ih hp u hup hgu

private theorem label_eq_false_of_loss {j : μ} {w v : V} (hw : w ∈ T.losses j)
    (hwv : T.IsAncestor w v) :
    T.label v j = false := by
  by_contra hv
  rw [Bool.not_eq_false] at hv
  obtain ⟨g, hg, hgv⟩ := T.exists_gain_isAncestor j v hv
  rcases T.isAncestor_total hgv hwv with hgw | hwg
  · have := T.label_of_between hg v hv w hwv hgw
    rw [hw.2.2] at this
    exact Bool.false_ne_true this
  · obtain ⟨g', hg', hgp⟩ := T.exists_gain_isAncestor j _ hw.2.1
    have : g' = g := T.gains_subsingleton j hg' hg
    subst this
    exact T.not_isAncestor_parent hw.1 (hwg.trans hgp)

private theorem loss_unique {j : μ} {w w' v : V} (hw : w ∈ T.losses j) (hw' : w' ∈ T.losses j)
    (hwv : T.IsAncestor w v) (hwv' : T.IsAncestor w' v) : w = w' := by
  have strict : ∀ {a b : V}, a ∈ T.losses j → b ∈ T.losses j → T.IsAncestor a b → a = b := by
    intro a b ha hb hab
    rcases T.isAncestor_iff.mp hab with h | h
    · exact h
    · have := T.label_eq_false_of_loss ha h
      rw [hb.2.1] at this
      simp at this
  rcases T.isAncestor_total hwv hwv' with h | h
  · exact strict hw hw' h
  · exact (strict hw' hw h).symm

private theorem gain_or_loss_of_isAncestor {j : μ} {g : V} (hg : g ∈ T.gains j) :
    ∀ v, T.IsAncestor g v → T.label v j = true ∨ ∃ w ∈ T.losses j, T.IsAncestor w v := by
  refine T.induction (fun h => absurd (T.isAncestor_root.mp h) hg.1) fun v hv ih hgv => ?_
  rcases T.isAncestor_iff.mp hgv with rfl | hgp
  · exact Or.inl hg.2.2
  · rcases ih hgp with hp | ⟨w, hw, hwp⟩
    · cases hl : T.label v j
      · exact Or.inr ⟨v, ⟨hv, hp, hl⟩, T.isAncestor_refl v⟩
      · exact Or.inl rfl
    · exact Or.inr ⟨w, hw, hwp.trans (T.isAncestor_parent v)⟩

private theorem nonempty_lossEmbedding (j : μ) : Nonempty (T.losses j ↪ Fin k) := by
  classical
  have := Fintype.ofFinite V
  have : Fintype (T.losses j) := Fintype.ofFinite _
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact T.losses_ncard_le j

open Classical in
/-- An index in `{0, …, k - 1}` of each edge that loses mutation `j`, injective on those edges. -/
private noncomputable def lossIndex (j : μ) (w : V) : ℕ :=
  if hw : w ∈ T.losses j then (Classical.choice (T.nonempty_lossEmbedding j) ⟨w, hw⟩ : ℕ) else 0

private theorem lossIndex_lt {j : μ} {w : V} (hw : w ∈ T.losses j) : T.lossIndex j w < k := by
  simp only [lossIndex, hw, dite_true]
  exact Fin.isLt _

private theorem lossIndex_injOn {j : μ} {w w' : V} (hw : w ∈ T.losses j) (hw' : w' ∈ T.losses j)
    (h : T.lossIndex j w = T.lossIndex j w') : w = w' := by
  simp only [lossIndex, hw, hw', dite_true] at h
  exact congrArg Subtype.val ((Classical.choice (T.nonempty_lossEmbedding j)).injective
    (Fin.ext h))

open Classical in
/-- The state of mutation `j` at node `v`: `1` if `v` carries `j`, `2 +` the index of the loss edge
above `v` if one exists, else `0`. -/
private noncomputable def nodeState (v : V) (j : μ) : ℕ :=
  if T.label v j = true then 1 else
    if h : ∃ w ∈ T.losses j, T.IsAncestor w v then 2 + T.lossIndex j h.choose else 0

private theorem nodeState_le (v : V) (j : μ) : T.nodeState v j ≤ k + 1 := by
  unfold nodeState
  split_ifs with h₁ h₂
  · omega
  · have := T.lossIndex_lt h₂.choose_spec.1
    omega
  · omega

private theorem nodeState_eq_one (v : V) (j : μ) : T.nodeState v j = 1 ↔ T.label v j = true := by
  unfold nodeState
  split_ifs with h₁ h₂
  · simp [h₁]
  · exact ⟨fun h => by omega, fun h => absurd h h₁⟩
  · simp [h₁]

private theorem one_le_nodeState_iff (v : V) (j : μ) :
    1 ≤ T.nodeState v j ↔ ∃ g ∈ T.gains j, T.IsAncestor g v := by
  constructor
  · unfold nodeState
    split_ifs with h₁ h₂
    · exact fun _ => T.exists_gain_isAncestor j v h₁
    · intro _
      obtain ⟨hw, hwv⟩ := h₂.choose_spec
      obtain ⟨g, hg, hgp⟩ := T.exists_gain_isAncestor j _ hw.2.1
      exact ⟨g, hg, (hgp.trans (T.isAncestor_parent _)).trans hwv⟩
    · omega
  · rintro ⟨g, hg, hgv⟩
    unfold nodeState
    rcases T.gain_or_loss_of_isAncestor hg v hgv with h | h
    · simp [h]
    · split_ifs <;> omega

private theorem nodeState_eq_add_two_iff (v : V) (j : μ) (s : ℕ) :
    T.nodeState v j = s + 2 ↔ ∃ w ∈ T.losses j, T.lossIndex j w = s ∧ T.IsAncestor w v := by
  constructor
  · unfold nodeState
    split_ifs with h₁ h₂
    · intro h; omega
    · intro h
      exact ⟨h₂.choose, h₂.choose_spec.1, by omega, h₂.choose_spec.2⟩
    · exact False.elim
  · rintro ⟨w, hw, rfl, hwv⟩
    have hl := T.label_eq_false_of_loss hw hwv
    have h : ∃ w ∈ T.losses j, T.IsAncestor w v := ⟨w, hw, hwv⟩
    have hc : h.choose = w := T.loss_unique h.choose_spec.1 hw h.choose_spec.2 hwv
    unfold nodeState
    simp only [hl, Bool.false_eq_true, ite_false, h, dite_true, hc]
    omega

/-- The k-completion read off a k-Dollo phylogeny at its leaves. -/
private noncomputable def completion : Matrix ι μ ℕ :=
  fun i j => T.nodeState (T.leaf i) j

private theorem not_threeGametes {U U' : Set V} (hU : U.Subsingleton) (hU' : U'.Subsingleton)
    {χ ψ : ι → Bool} (hχ : ∀ i, χ i = true ↔ ∃ u ∈ U, T.IsAncestor u (T.leaf i))
    (hψ : ∀ i, ψ i = true ↔ ∃ u ∈ U', T.IsAncestor u (T.leaf i)) :
    ¬ ((∃ x, χ x = true ∧ ψ x = false) ∧ (∃ x, χ x = false ∧ ψ x = true) ∧
      ∃ x, χ x = true ∧ ψ x = true) := by
  rintro ⟨⟨x, hx, hx'⟩, ⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩
  obtain ⟨u, hu, hux⟩ := (hχ x).mp hx
  obtain ⟨u₁, hu₁, huz⟩ := (hχ z).mp hz
  obtain ⟨u', hu', huy⟩ := (hψ y).mp hy'
  obtain ⟨u'₁, hu'₁, huz'⟩ := (hψ z).mp hz'
  obtain rfl : u₁ = u := hU hu₁ hu
  obtain rfl : u'₁ = u' := hU' hu'₁ hu'
  rcases T.isAncestor_total huz huz' with h | h
  · have := (hχ y).mpr ⟨u₁, hu₁, h.trans huy⟩
    rw [hy] at this
    exact Bool.false_ne_true this
  · have := (hψ x).mpr ⟨u'₁, hu'₁, h.trans hux⟩
    rw [hx'] at this
    exact Bool.false_ne_true this

private theorem isKDolloCompletion_completion : IsKDolloCompletion k A T.completion := by
  have hK : IsKCompletion k A T.completion := isKCompletion_iff.mpr fun i j =>
    ⟨T.nodeState_le _ _, by rw [completion, nodeState_eq_one, T.label_leaf]⟩
  rw [isKDolloCompletion_iff_not_fourGametes hK]
  have col : ∀ p : μ × Fin (k + 1), ∃ U : Set V, U.Subsingleton ∧
      ∀ i, expansion k T.completion i p = true ↔ ∃ u ∈ U, T.IsAncestor u (T.leaf i) := by
    rintro ⟨j, t⟩
    by_cases ht : t = 0
    · subst ht
      refine ⟨T.gains j, T.gains_subsingleton j, fun i => ?_⟩
      rw [expansion_zero, decide_eq_true_iff]
      exact T.one_le_nodeState_iff _ _
    · have ht' := Fin.val_ne_zero_iff.mpr ht
      refine ⟨{w | w ∈ T.losses j ∧ T.lossIndex j w + 2 = t + 1}, ?_, fun i => ?_⟩
      · intro a ha b hb
        exact T.lossIndex_injOn ha.1 hb.1 (by have := ha.2; have := hb.2; omega)
      · rw [expansion_of_ne_zero _ _ ht, decide_eq_true_iff]
        obtain ⟨s, hs⟩ : ∃ s, (t : ℕ) + 1 = s + 2 := ⟨t - 1, by omega⟩
        rw [hs, completion, nodeState_eq_add_two_iff]
        constructor
        · rintro ⟨w, hw, hws, hwv⟩
          exact ⟨w, ⟨hw, by omega⟩, hwv⟩
        · rintro ⟨w, ⟨hw, hws⟩, hwv⟩
          exact ⟨w, hw, by omega, hwv⟩
  intro p q h
  rw [fourGametes_withNormal_iff] at h
  obtain ⟨U, hU, hχ⟩ := col p
  obtain ⟨U', hU', hψ⟩ := col q
  exact T.not_threeGametes hU hU' hχ hψ h

end KDolloPhylogeny

/-- **Every k-Dollo phylogeny matrix has a k-Dollo completion**: from a k-Dollo phylogeny of `A`,
give cell `i` and mutation `j` the state `1` if the leaf of `i` carries `j`, the state `s + 2` if
the leaf lies below the edge with index `s ∈ {0, …, k - 1}` among the at most `k` edges that lose
`j`, and `0` otherwise. -/
theorem IsKDolloPhylogenyMatrix.exists_isKDolloCompletion {k : ℕ} {A : Matrix ι μ Bool}
    (h : IsKDolloPhylogenyMatrix k A) : ∃ B, IsKDolloCompletion k A B := by
  obtain ⟨V, _, ⟨T⟩⟩ := h
  exact ⟨T.completion, T.isKDolloCompletion_completion⟩

end Phylogeny

/-! ### The tree of a laminar family of cell sets -/

namespace LaminarTree

variable {ι κ : Type} [DecidableEq ι] [Fintype κ] (col : κ → Finset ι)

/-- The nonempty column sets. -/
private def clusters : Finset (Finset ι) :=
  (univ.image col).filter Finset.Nonempty

/-- Nodes: a root, one node per cluster, one leaf per cell. -/
private abbrev Node := Option {C // C ∈ clusters col} ⊕ ι

/-- A member of `s` of least cardinality. -/
private noncomputable def smallest (s : Finset (Finset ι)) (h : s.Nonempty) : Finset ι :=
  (s.exists_min_image card h).choose

omit [DecidableEq ι] in
private theorem smallest_mem {s : Finset (Finset ι)} (h : s.Nonempty) : smallest s h ∈ s :=
  (s.exists_min_image card h).choose_spec.1

omit [DecidableEq ι] in
private theorem card_smallest_le {s : Finset (Finset ι)} (h : s.Nonempty) {D : Finset ι}
    (hD : D ∈ s) :
    (smallest s h).card ≤ D.card :=
  (s.exists_min_image card h).choose_spec.2 D hD

/-- The parent map of the tree of clusters: the smallest cluster strictly above a cluster, or
containing a cell, else the root. -/
private noncomputable def parent : Node col → Node col
  | .inl none => .inl none
  | .inl (some C) =>
    if h : ((clusters col).filter (C.1 ⊂ ·)).Nonempty then
      .inl (some ⟨smallest _ h, (mem_filter.mp (smallest_mem h)).1⟩)
    else .inl none
  | .inr i =>
    if h : ((clusters col).filter (i ∈ ·)).Nonempty then
      .inl (some ⟨smallest _ h, (mem_filter.mp (smallest_mem h)).1⟩)
    else .inl none

variable {col}

private theorem nonempty_of_mem_clusters {C : Finset ι} (hC : C ∈ clusters col) : C.Nonempty :=
  (mem_filter.mp hC).2

private theorem mem_clusters {C : Finset ι} : C ∈ clusters col ↔ (∃ p, col p = C) ∧ C.Nonempty := by
  simp [clusters]

variable (hlam : ∀ p q, col p ⊆ col q ∨ col q ⊆ col p ∨ Disjoint (col p) (col q))
include hlam

private theorem nested_of_mem {C D : Finset ι} (hC : C ∈ clusters col)
    (hD : D ∈ clusters col) {i : ι} (hiC : i ∈ C) (hiD : i ∈ D) : C ⊆ D ∨ D ⊆ C := by
  obtain ⟨⟨p, rfl⟩, -⟩ := mem_clusters.mp hC
  obtain ⟨⟨q, rfl⟩, -⟩ := mem_clusters.mp hD
  rcases hlam p q with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (disjoint_left.mp h hiC) (not_not.mpr hiD)

private theorem smallest_subset {s : Finset (Finset ι)} (hs : s ⊆ clusters col) {i : ι}
    (hi : ∀ D ∈ s, i ∈ D) (h : s.Nonempty) {D : Finset ι} (hD : D ∈ s) :
    smallest s h ⊆ D := by
  have hP := smallest_mem h
  rcases nested_of_mem hlam (hs hP) (hs hD) (hi _ hP) (hi _ hD) with h₁ | h₁
  · exact h₁
  · exact (eq_of_subset_of_card_le h₁ (card_smallest_le h hD)).ge

private theorem parent_cluster_spec (C : {C // C ∈ clusters col}) {D : Finset ι}
    (hD : D ∈ clusters col) (hCD : C.1 ⊂ D) :
    ∃ P : {C // C ∈ clusters col}, parent col (.inl (some C)) = .inl (some P) ∧
      C.1 ⊂ P.1 ∧ P.1 ⊆ D := by
  have hne : ((clusters col).filter (C.1 ⊂ ·)).Nonempty := ⟨D, mem_filter.mpr ⟨hD, hCD⟩⟩
  obtain ⟨i, hi⟩ := nonempty_of_mem_clusters C.2
  refine ⟨⟨smallest _ hne, (mem_filter.mp (smallest_mem hne)).1⟩,
    by simp only [parent, hne, dite_true], (mem_filter.mp (smallest_mem hne)).2,
    smallest_subset hlam (i := i) (filter_subset _ _) ?_ hne (mem_filter.mpr ⟨hD, hCD⟩)⟩
  intro E hE
  exact (mem_filter.mp hE).2.subset hi

private theorem parent_leaf_spec (i : ι) {D : Finset ι} (hD : D ∈ clusters col) (hiD : i ∈ D) :
    ∃ P : {C // C ∈ clusters col}, parent col (.inr i) = .inl (some P) ∧ i ∈ P.1 ∧ P.1 ⊆ D := by
  have hne : ((clusters col).filter (i ∈ ·)).Nonempty := ⟨D, mem_filter.mpr ⟨hD, hiD⟩⟩
  refine ⟨⟨smallest _ hne, (mem_filter.mp (smallest_mem hne)).1⟩,
    by simp only [parent, hne, dite_true], (mem_filter.mp (smallest_mem hne)).2,
    smallest_subset hlam (i := i) (filter_subset _ _) ?_ hne (mem_filter.mpr ⟨hD, hiD⟩)⟩
  intro E hE
  exact (mem_filter.mp hE).2

omit hlam in
private theorem parent_cluster_cases (C : {C // C ∈ clusters col}) :
    parent col (.inl (some C)) = .inl none ∨
      ∃ P : {C // C ∈ clusters col}, parent col (.inl (some C)) = .inl (some P) ∧ C.1 ⊂ P.1 := by
  by_cases hne : ((clusters col).filter (C.1 ⊂ ·)).Nonempty
  · exact Or.inr ⟨⟨smallest _ hne, (mem_filter.mp (smallest_mem hne)).1⟩,
      by simp only [parent, hne, dite_true], (mem_filter.mp (smallest_mem hne)).2⟩
  · exact Or.inl (by simp only [parent, hne, dite_false])

omit hlam in
private theorem parent_leaf_cases (i : ι) :
    parent col (.inr i) = .inl none ∨
      ∃ P : {C // C ∈ clusters col}, parent col (.inr i) = .inl (some P) ∧ i ∈ P.1 := by
  by_cases hne : ((clusters col).filter (i ∈ ·)).Nonempty
  · exact Or.inr ⟨⟨smallest _ hne, (mem_filter.mp (smallest_mem hne)).1⟩,
      by simp only [parent, hne, dite_true], (mem_filter.mp (smallest_mem hne)).2⟩
  · exact Or.inl (by simp only [parent, hne, dite_false])

omit hlam in
private theorem parent_ne_inr (v : Node col) (i : ι) : parent col v ≠ .inr i := by
  rcases v with (_ | C) | j
  · simp [parent]
  · rcases parent_cluster_cases C with h | ⟨P, h, -⟩ <;> rw [h] <;> simp
  · rcases parent_leaf_cases (col := col) j with h | ⟨P, h, -⟩ <;> rw [h] <;> simp

variable [Fintype ι]

omit hlam in
/-- The rooted tree of the clusters. -/
private noncomputable def tree : RootedTree (Node col) where
  root := .inl none
  parent := parent col
  parent_root := rfl
  exists_rank := by
    refine ⟨fun v => match v with
      | .inl none => 0
      | .inl (some C) => Fintype.card ι + 1 - C.1.card
      | .inr _ => Fintype.card ι + 1, ?_⟩
    intro v hv
    have hle (C : Finset ι) : C.card ≤ Fintype.card ι := card_le_univ C
    rcases v with (_ | C) | i
    · exact absurd rfl hv
    · rcases parent_cluster_cases C with h | ⟨P, h, hCP⟩
      · rw [h]
        have := hle C.1
        dsimp only
        omega
      · rw [h]
        have := card_lt_card hCP
        have := hle P.1
        dsimp only
        omega
    · rcases parent_leaf_cases (col := col) i with h | ⟨P, h, hiP⟩
      · rw [h]
        dsimp only
        omega
      · rw [h]
        have := card_pos.mpr ⟨i, hiP⟩
        have := hle P.1
        dsimp only
        omega

omit hlam in
@[simp]
private theorem tree_parent : (tree (col := col)).parent = parent col :=
  rfl

omit hlam in
@[simp]
private theorem tree_root : (tree (col := col)).root = .inl none :=
  rfl

private theorem isLeaf_iff (v : Node col) : (tree (col := col)).IsLeaf v ↔ ∃ i, .inr i = v := by
  constructor
  · rintro ⟨hroot, hchild⟩
    rcases v with (_ | C) | i
    · exact absurd rfl hroot
    · exfalso
      obtain ⟨i, hiC⟩ := nonempty_of_mem_clusters C.2
      by_cases hs : ((clusters col).filter (fun D => i ∈ D ∧ D ⊂ C.1)).Nonempty
      · obtain ⟨D, hD, hmax⟩ := ((clusters col).filter fun D => i ∈ D ∧ D ⊂ C.1).exists_max_image
          card hs
        obtain ⟨hDc, hiD, hDC⟩ := mem_filter.mp hD
        obtain ⟨P, hP, hDP, hPC⟩ := parent_cluster_spec hlam ⟨D, hDc⟩ C.2 hDC
        refine hchild (.inl (some ⟨D, hDc⟩)) (by simp [tree]) ?_
        rw [tree_parent]
        rw [hP]
        congr 2
        apply Subtype.ext
        by_contra hne
        have hPs : P.1 ∈ (clusters col).filter (fun D => i ∈ D ∧ D ⊂ C.1) :=
          mem_filter.mpr ⟨P.2, hDP.subset hiD, ssubset_of_subset_of_ne hPC hne⟩
        exact absurd (hmax _ hPs) (not_le.mpr (card_lt_card hDP))
      · obtain ⟨P, hP, hiP, hPC⟩ := parent_leaf_spec hlam i C.2 hiC
        refine hchild (.inr i) (by simp [tree]) ?_
        rw [tree_parent]
        rw [hP]
        congr 2
        apply Subtype.ext
        by_contra hne
        exact hs ⟨P.1, mem_filter.mpr ⟨P.2, hiP, ssubset_of_subset_of_ne hPC hne⟩⟩
    · exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨by simp [tree], fun w _ => parent_ne_inr w i⟩

omit hlam in
variable (col) in
/-- Whether a node lies inside the column set `col p` (the root lies in none). -/
private def has (p : κ) : Node col → Bool
  | .inl none => false
  | .inl (some C) => decide (C.1 ⊆ col p)
  | .inr i => decide (i ∈ col p)

omit hlam [Fintype ι] in
private theorem has_of_has_parent {p : κ} {v : Node col} (h : has col p (parent col v) = true) :
    has col p v = true := by
  rcases v with (_ | C) | i
  · simpa [parent] using h
  · rcases parent_cluster_cases C with hP | ⟨P, hP, hCP⟩ <;> rw [hP] at h
    · simp [has] at h
    · simp only [has, decide_eq_true_eq] at h ⊢
      exact hCP.subset.trans h
  · rcases parent_leaf_cases (col := col) i with hP | ⟨P, hP, hiP⟩ <;> rw [hP] at h
    · simp [has] at h
    · simp only [has, decide_eq_true_eq] at h ⊢
      exact h hiP

omit [Fintype ι] in
private theorem eq_of_has_of_not_has_parent {p : κ} {v : Node col} (h : has col p v = true)
    (h' : has col p (parent col v) = false) :
    ∃ hc : col p ∈ clusters col, v = .inl (some ⟨col p, hc⟩) := by
  rcases v with (_ | C) | i
  · simp [has] at h
  · simp only [has, decide_eq_true_eq] at h
    have hc : col p ∈ clusters col :=
      mem_clusters.mpr ⟨⟨p, rfl⟩, Finset.Nonempty.mono h (nonempty_of_mem_clusters C.2)⟩
    refine ⟨hc, ?_⟩
    by_cases he : C.1 = col p
    · exact congrArg (fun C => Sum.inl (some C)) (Subtype.ext he)
    · obtain ⟨P, hP, -, hPD⟩ := parent_cluster_spec hlam C hc (ssubset_of_subset_of_ne h he)
      rw [hP] at h'
      simp [has, hPD] at h'
  · simp only [has, decide_eq_true_eq] at h
    have hc : col p ∈ clusters col := mem_clusters.mpr ⟨⟨p, rfl⟩, ⟨i, h⟩⟩
    obtain ⟨P, hP, -, hPD⟩ := parent_leaf_spec hlam i hc h
    rw [hP] at h'
    simp [has, hPD] at h'

end LaminarTree

/-! ### From a k-Dollo completion to a k-Dollo phylogeny -/

section Sufficiency

variable {ι μ : Type} [Finite ι] [Finite μ] {k : ℕ} {A : Matrix ι μ Bool}
  {B : Matrix ι μ ℕ}

omit [Finite ι] [Finite μ] in
private theorem state_eq_one_iff {i : ι} {j : μ} (hb : B i j ≤ k + 1) :
    (1 ≤ B i j ∧ ∀ t : Fin (k + 1), t ≠ 0 → expansion k B i (j, t) = false) ↔ B i j = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hne
    have ht : (⟨B i j - 1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
      omega
    have := h2 _ ht
    rw [expansion_of_ne_zero _ _ ht] at this
    simp only [decide_eq_false_iff_not] at this
    omega
  · intro h
    refine ⟨by omega, fun t ht => ?_⟩
    rw [expansion_of_ne_zero _ _ ht]
    have := Fin.val_ne_zero_iff.mpr ht
    simp only [decide_eq_false_iff_not]
    omega

open LaminarTree in
/-- **Every k-Dollo completion gives a k-Dollo phylogeny**: over finitely many cells and mutations,
if `A` has a k-Dollo completion `B`, the nonempty cell sets of the columns of the binary expansion
of `B` are pairwise nested or disjoint, and the tree of these sets under inclusion, below a root
and above one leaf per cell, labelled by the expansion, is a k-Dollo phylogeny of `A`. -/
theorem IsKDolloCompletion.isKDolloPhylogenyMatrix (h : IsKDolloCompletion k A B) :
    IsKDolloPhylogenyMatrix k A := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite μ
  have hK := h.1
  have hlam : ∀ p q, colSet (expansion k B) p ⊆ colSet (expansion k B) q ∨
      colSet (expansion k B) q ⊆ colSet (expansion k B) p ∨
        Disjoint (colSet (expansion k B) p) (colSet (expansion k B) q) := fun p q =>
    (not_fourGametes_withNormal_iff _ p q).mp ((isKDolloCompletion_iff_not_fourGametes hK).mp h p q)
  set col := colSet (expansion k B) with hcol
  let lab : Node col → μ → Bool := fun v j =>
    decide (has col (j, 0) v = true ∧ ∀ t : Fin (k + 1), t ≠ 0 → has col (j, t) v = false)
  have lab_true {v : Node col} {j : μ} : lab v j = true ↔
      has col (j, 0) v = true ∧ ∀ t : Fin (k + 1), t ≠ 0 → has col (j, t) v = false := by
    simp [lab]
  have lab_false {v : Node col} {j : μ} (h0 : has col (j, 0) v = true) : lab v j = false ↔
      ∃ t : Fin (k + 1), t ≠ 0 ∧ has col (j, t) v = true := by
    simp [lab, h0]
  refine ⟨Node col, inferInstance, ⟨{
    toRootedTree := tree
    label := lab
    label_root := fun j => by simp [lab, has]
    leaf := Sum.inr
    leaf_injective := Sum.inr_injective
    isLeaf_iff := isLeaf_iff hlam
    label_leaf := ?_
    gains_subsingleton := ?_
    losses_ncard_le := ?_ }⟩⟩
  · intro i
    funext j
    rw [Bool.eq_iff_iff, lab_true, ← (hK i j).2.1, ← state_eq_one_iff (hK i j).1]
    simp [has, hcol, colSet, expansion_zero]
  · intro j v hv w hw
    have key : ∀ x : Node col, x ≠ tree.root → lab (tree.parent x) j = false →
        lab x j = true → ∃ hc : col (j, 0) ∈ clusters col, x = .inl (some ⟨col (j, 0), hc⟩) := by
      intro x _ hpx hx
      obtain ⟨hx0, hxt⟩ := lab_true.mp hx
      refine eq_of_has_of_not_has_parent hlam hx0 ?_
      by_contra hp0
      rw [Bool.not_eq_false] at hp0
      obtain ⟨t, ht, hpt⟩ := (lab_false hp0).mp hpx
      have := has_of_has_parent hpt
      rw [hxt t ht] at this
      exact Bool.false_ne_true this
    obtain ⟨hc, rfl⟩ := key v hv.1 hv.2.1 hv.2.2
    obtain ⟨hc', rfl⟩ := key w hw.1 hw.2.1 hw.2.2
    rfl
  · intro j
    let node : Fin (k + 1) → Node col := fun t =>
      if hc : col (j, t) ∈ clusters col then .inl (some ⟨col (j, t), hc⟩) else .inl none
    have hsub : {v | v ≠ tree.root ∧ lab (tree.parent v) j = true ∧ lab v j = false} ⊆
        node '' ↑(univ.erase (0 : Fin (k + 1))) := by
      rintro v ⟨-, hpv, hv⟩
      obtain ⟨hp0, hpt⟩ := lab_true.mp hpv
      obtain ⟨t, ht, hvt⟩ := (lab_false (has_of_has_parent hp0)).mp hv
      obtain ⟨hc, rfl⟩ := eq_of_has_of_not_has_parent hlam hvt (hpt t ht)
      exact ⟨t, by simp [ht], by simp [node, hc]⟩
    calc _ ≤ (node '' ↑(univ.erase (0 : Fin (k + 1)))).ncard := Set.ncard_le_ncard hsub
      _ ≤ (↑(univ.erase (0 : Fin (k + 1))) : Set (Fin (k + 1))).ncard := Set.ncard_image_le
      _ = k := by rw [Set.ncard_coe_finset, card_erase_of_mem (mem_univ _), card_univ,
          Fintype.card_fin, Nat.add_sub_cancel]

end Sufficiency

/-! ### The characterization -/

/-- **k-Dollo completions characterize k-Dollo phylogeny matrices**: for finitely many cells and
mutations and every `k ≥ 0`, a binary mutation matrix `A` is a k-Dollo phylogeny matrix if and only
if it has a k-Dollo completion `B ∈ {0, …, k + 1}^{n × m}`. The matrix with no rows satisfies both
sides.

Source: P. Sashittal, H. Zhang, C. A. Iacobuzio-Donahue and B. J. Raphael, *ConDoR: tumor phylogeny
inference with a copy-number constrained mutation loss model*, Genome Biology 24 (2023) 272,
<https://doi.org/10.1186/s13059-023-03106-5>, PMCID PMC10688497, Methods, section "Characterization
of constrained k-Dollo phylogenies", Theorem 1, which credits the theorem to M. El-Kebir, *SPhyR:
tumor phylogeny estimation from single-cell sequencing data under loss and error*, Bioinformatics 34
(2018) i671–i679, <https://doi.org/10.1093/bioinformatics/bty589>. -/
theorem isKDolloPhylogenyMatrix_iff {ι μ : Type} [Finite ι] [Finite μ]
    (k : ℕ) (A : Matrix ι μ Bool) :
    IsKDolloPhylogenyMatrix k A ↔ ∃ B, IsKDolloCompletion k A B :=
  ⟨IsKDolloPhylogenyMatrix.exists_isKDolloCompletion,
    fun ⟨_, hB⟩ => hB.isKDolloPhylogenyMatrix⟩

/-- **0-Dollo phylogeny matrices by the four-gamete test**: for finitely many cells and mutations,
`A` is a 0-Dollo phylogeny matrix exactly when no two columns of `A`, with an all-zero normal row
added, show all four gametes `(0,0), (0,1), (1,0), (1,1)`; equivalently, no three cells show
`(1,0)`, `(0,1)` and `(1,1)` in two columns. -/
theorem isKDolloPhylogenyMatrix_zero_iff {ι μ : Type} [Finite ι] [Finite μ]
    (A : Matrix ι μ Bool) :
    IsKDolloPhylogenyMatrix 0 A ↔
      ∀ j j', ¬ Splits.FourGametes (withNormal A · j) (withNormal A · j') := by
  rw [isKDolloPhylogenyMatrix_iff]
  have hexp : ∀ B : Matrix ι μ ℕ, IsKCompletion 0 A B → expansion 0 B = fun i p => A i p.1 := by
    intro B hB
    funext i p
    obtain ⟨j, t⟩ := p
    obtain rfl : t = 0 := Fin.fin_one_eq_zero t
    rw [expansion_zero]
    have h1 := (hB i j).1
    have h2 := (hB i j).2.1
    by_cases hA : A i j = true
    · rw [hA, decide_eq_true_iff]
      have := h2.mpr hA
      omega
    · have := mt h2.mp hA
      rw [Bool.not_eq_true] at hA
      rw [hA, decide_eq_false_iff_not]
      omega
  constructor
  · rintro ⟨B, hB⟩ j j'
    have := (isKDolloCompletion_iff_not_fourGametes hB.1).mp hB (j, 0) (j', 0)
    rwa [hexp B hB.1] at this
  · intro h
    have hK : IsKCompletion 0 A (fun i j => if A i j then 1 else 0) :=
      isKCompletion_iff.mpr fun i j => by cases A i j <;> simp
    refine ⟨_, (isKDolloCompletion_iff_not_fourGametes hK).mpr ?_⟩
    rw [hexp _ hK]
    rintro ⟨j, t⟩ ⟨j', t'⟩
    exact h j j'

/-- **0-Dollo phylogeny matrices are perfect phylogeny matrices**: with at least one cell and
finitely many mutations, `A` is a 0-Dollo phylogeny matrix exactly when the matrix `withNormal A`,
on the cells and the normal cell, has an unrooted binary perfect phylogeny. -/
theorem isKDolloPhylogenyMatrix_zero_iff_exists_isPerfectPhylogeny {ι μ : Type} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] [Finite μ] (A : Matrix ι μ Bool) :
    IsKDolloPhylogenyMatrix 0 A ↔ ∃ T, Splits.IsPerfectPhylogeny T (withNormal A) := by
  rw [isKDolloPhylogenyMatrix_zero_iff, Splits.exists_perfectPhylogeny_iff
    (by simpa using Fintype.card_pos (α := ι))]

/-- **Forbidden submatrices use distinct rows and columns**: if the rows `r 0, r 1, r 2` and columns
`c 0, c 1` of `B` form a forbidden `3 × 2` matrix, then the three rows are distinct and the two
columns are distinct. -/
theorem injective_of_submatrix_mem_forbiddenPatterns {ι μ : Type} {k : ℕ} {B : Matrix ι μ ℕ}
    {r : Fin 3 → ι} {c : Fin 2 → μ} (h : B.submatrix r c ∈ forbiddenPatterns k) :
    Function.Injective r ∧ Function.Injective c := by
  rw [mem_forbiddenPatterns] at h
  simp only [Matrix.submatrix_apply, gainedStates, lossStates, mem_Icc] at h
  constructor
  · intro a b hab
    have e₀ : B (r a) (c 0) = B (r b) (c 0) := by rw [hab]
    have e₁ : B (r a) (c 1) = B (r b) (c 1) := by rw [hab]
    fin_cases a <;> fin_cases b <;> simp at e₀ e₁ ⊢ <;> omega
  · intro a b hab
    have e₀ : B (r 0) (c a) = B (r 0) (c b) := by rw [hab]
    have e₁ : B (r 1) (c a) = B (r 1) (c b) := by rw [hab]
    have e₂ : B (r 2) (c a) = B (r 2) (c b) := by rw [hab]
    fin_cases a <;> fin_cases b <;> simp at e₀ e₁ e₂ ⊢ <;> omega

end Domains.Biology.CancerGenomics.KDolloCompletion
