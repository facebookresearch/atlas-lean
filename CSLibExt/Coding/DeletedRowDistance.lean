/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode

/-!
# Minimum distance from deleted generator rows

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.13(1)–(3), pp. 448–449.
-/

@[expose] public section

namespace Cslib.CodingTheory.LinearCode

open Finset Matrix

variable {F κ ι : Type*} [Field F]

/-- **Span after deleting one generator row.**
For a matrix $G$ over a field $F$, with rows indexed by $\kappa$ and coordinates by $\iota$,
the deleted-row code at $i\in\kappa$ is the subspace of $F^\iota$ spanned by $G_j$ for all
$j\ne i$. This construction does not require the rows to be independent.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.13, pp. 448–449 (deleted-row codes). -/
def deletedRowSpan (G : Matrix κ ι F) (i : κ) : LinearCode F ι :=
  Submodule.span F (G.row '' {i}ᶜ)

variable [Fintype κ] [Fintype ι] [DecidableEq F]

/-- **Every active row gives an exact weight witness after deletion.**
Let $G$ be any matrix over a field $F$ with decidable equality, with finitely many rows and
coordinates. For any coefficient vector $m$ and any index $i$ with $m_i\ne0$, put $u=mG$.
There is a word $v$ in the span of the rows other than $i$ such that $G_i-v=m_i^{-1}u$.
In particular the number of positions where $G_i$ and $v$ differ equals the weight of $u$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.13(2), p. 448, asks for some deleted row at
distance at most the weight of a nonzero codeword. Following its normalization hint, this
proves an exact vector and weight identity for each nonzero coefficient of a given
representation, even without row independence. -/
theorem deletedRow_weight_witness (G : Matrix κ ι F) (m : κ → F) (i : κ) (hi : m i ≠ 0) :
    ∃ v ∈ deletedRowSpan G i, G.row i - v = (m i)⁻¹ • encode G m ∧
      hammingDist (G.row i) v = hammingNorm (encode G m) := by
  classical
  let rest := ∑ j ∈ univ.erase i, m j • G.row j
  have hrest : rest ∈ deletedRowSpan G i := by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, ne_of_mem_erase hj, rfl⟩)
  have hu : encode G m = rest + m i • G.row i :=
    (vecMul_eq_sum m G).trans (sum_erase_add univ _ (mem_univ i)).symm
  let v := -((m i)⁻¹ • rest)
  have hv : v ∈ deletedRowSpan G i := Submodule.neg_mem _ (Submodule.smul_mem _ _ hrest)
  have he : G.row i - v = (m i)⁻¹ • encode G m := by
    rw [hu, smul_add, smul_smul, inv_mul_cancel₀ hi, one_smul, add_comm]
    exact sub_neg_eq_add ..
  refine ⟨v, hv, he, ?_⟩
  rw [hammingDist_eq_hammingNorm_sub, he]
  exact hammingNorm_smul (β := fun _ : ι ↦ F) (k := (m i)⁻¹)
    (fun _ ↦ mul_right_injective₀ (inv_ne_zero hi)) _

/-- **Minimum distance equals the least distance of a deleted row to the remaining span.**
Let $G$ be a matrix over a field with decidable equality, with finite row and coordinate sets.
Assume the rows are linearly independent. Let $C$ be their code and $C_i$ the span with row
$i$ deleted. Write $d_i$ for the infimum over $v\in C_i$ of the Hamming distance from $G_i$ to
$v$, counting disagreeing coordinates. Then $d(C)=\inf_i d_i$. Every nonzero word of $C$ has
weight equal to a distance from some row to some word in its deleted-row span. If the row set
is nonempty, a row and a word attain both minima. With no rows, both infima are infinite.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.7, Exercise 23.13(1)–(3), pp. 448–449, asks for lower bounds
for the deleted rows of a finite-field generator and for one attaining the code distance. Here
the infimum identity is proved for independent rows over any field, with simultaneous
attainment when there is a row and infinite infima for the empty row set; no complexity
reduction is claimed. -/
theorem minDist_eq_iInf_deletedRow (G : Matrix κ ι F) (hG : LinearIndependent F G.row) :
    let d (i : κ) := ⨅ v : deletedRowSpan G i, (hammingDist (G.row i) v.val : ℕ∞)
    (ofGenerator G).minDist = ⨅ i, d i ∧
      (∀ u ∈ ofGenerator G, u ≠ 0 → ∃ (i : κ) (v : deletedRowSpan G i),
        hammingDist (G.row i) v.val = hammingNorm u) ∧
      (Nonempty κ → ∃ (i : κ) (v : deletedRowSpan G i),
        d i = (ofGenerator G).minDist ∧ (hammingDist (G.row i) v.val : ℕ∞) = d i) := by
  classical
  intro d
  have hrow (i : κ) : G.row i ∈ ofGenerator G :=
    mem_ofGenerator_iff_mem_span_rows.mpr (Submodule.subset_span ⟨i, rfl⟩)
  have realize (u : ι → F) (hu : u ∈ ofGenerator G) (hn : u ≠ 0) :
      ∃ (i : κ) (v : deletedRowSpan G i), hammingDist (G.row i) v.val = hammingNorm u := by
    obtain ⟨m, rfl⟩ := mem_ofGenerator.mp hu
    have hm : ∃ i, m i ≠ 0 := by
      by_contra! h
      have hz : m = 0 := funext h
      exact hn (hz ▸ G.vecMulLinear.map_zero)
    obtain ⟨i, hi⟩ := hm
    obtain ⟨v, hv, _, he⟩ := deletedRow_weight_witness G m i hi
    exact ⟨i, ⟨v, hv⟩, he⟩
  have hmin : (ofGenerator G).minDist = ⨅ i, d i := by
    apply le_antisymm
    · refine le_iInf fun i ↦ le_iInf fun v ↦ ?_
      have hv := Submodule.span_mono (R := F) (Set.image_subset_range G.row {i}ᶜ) v.property
      exact minDist_le (hrow i) (mem_ofGenerator_iff_mem_span_rows.mpr hv)
        (fun he ↦ hG.notMem_span i (he ▸ v.property))
    · rw [minDist_eq_minWeight, le_minWeight_iff]
      intro u hu hn
      obtain ⟨i, v, he⟩ := realize u hu hn
      exact (iInf_le d i).trans ((iInf_le _ v).trans_eq
        (congrArg (fun n : ℕ ↦ (n : ℕ∞)) he))
  refine ⟨hmin, realize, fun _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := ciInf_mem d
  obtain ⟨v, hv⟩ := ciInf_mem (fun v : deletedRowSpan G i ↦ (hammingDist (G.row i) v.val : ℕ∞))
  exact ⟨i, v, hi.trans hmin.symm, hv⟩

end Cslib.CodingTheory.LinearCode
