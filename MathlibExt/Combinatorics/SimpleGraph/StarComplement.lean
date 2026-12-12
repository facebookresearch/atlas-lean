/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Reconstruction from a star complement

The outside coordinates of an adjacency eigenvector can be eliminated when the outside
induced subgraph avoids the eigenvalue. The remaining equation detects when every choice
of inside coordinates is allowed, and reconstructs the missing induced graph.
-/

namespace SimpleGraph

open Matrix Module LinearMap

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (μ : ℝ) (X : Finset V)

private abbrev Outside := {v : V // v ∉ X}
private abbrev A := (G.adjMatrix ℝ).submatrix (Subtype.val : X → V) (Subtype.val : X → V)
private abbrev B := (G.adjMatrix ℝ).submatrix (Subtype.val : Outside X → V) (Subtype.val : X → V)
private abbrev C := (G.adjMatrix ℝ).submatrix (Subtype.val : Outside X → V)
  (Subtype.val : Outside X → V)
private abbrev Q := μ • (1 : Matrix (Outside X) (Outside X) ℝ) - C G X
private abbrev E := Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin μ

/-- **Star set for a graph eigenvalue.**
For a finite simple graph and a real number $\mu$, a star set $X$ has size equal to the
dimension of the adjacency eigenspace at $\mu$, and the graph induced outside $X$ does not have
$\mu$ as an eigenvalue. If $\mu$ is absent from the whole graph, this makes $X$ empty.

Sources:
- Rowlinson and Tayfeh-Rezaie, [*Star complements in regular graphs*, Theorem 1.1(iii), p. 1](https://storre.stir.ac.uk/bitstream/1893/18507/1/RegSurveyVer4.pdf#page=3), citing Cvetković, Rowlinson and Simić, *Eigenspaces of Graphs*, Theorem 7.2.9, for an actual eigenvalue.
- M. N. Ellingham, [*Basic subgraphs and graph spectra*, Theorem 1.1 and the paragraph following it, p. 250](https://ajc.maths.uq.edu.au/download/8/ocr-ajc-v8-p247.pdf#page=4), for the equivalent basic-subgraph formulation on the shifted matrix. -/
@[expose] public def IsSpectralStarSet : Prop :=
  finrank ℝ (Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin μ) = X.card ∧
    IsUnit (μ • (1 : Matrix {v : V // v ∉ X} {v : V // v ∉ X} ℝ) -
      (G.adjMatrix ℝ).submatrix Subtype.val Subtype.val).det

private lemma blocks (v : V → ℝ) : v ∈ E G μ ↔
    A G X *ᵥ (v ∘ Subtype.val) + (B G X)ᵀ *ᵥ (v ∘ Subtype.val) = μ • (v ∘ Subtype.val) ∧
      B G X *ᵥ (v ∘ Subtype.val) = Q G μ X *ᵥ (v ∘ Subtype.val) := by
  rw [Module.End.mem_eigenspace_iff]; change G.adjMatrix ℝ *ᵥ v = _ ↔ _
  let e : X ⊕ Outside X ≃ V := Equiv.sumCompl (· ∈ X)
  have mat : (G.adjMatrix ℝ).submatrix e e = fromBlocks (A G X) (B G X)ᵀ (B G X) (C G X) := by
    ext (i | i) (j | j) <;> first | rfl | exact G.isSymm_adjMatrix.apply ..
  have blockEq := Matrix.submatrix_mulVec_equiv (G.adjMatrix ℝ) (v ∘ e) e e
  rw [mat, Matrix.fromBlocks_mulVec] at blockEq
  have cancel : (v ∘ e) ∘ e.symm = v := by ext i; simp
  rw [cancel] at blockEq
  have first (i : X) := (congrFun blockEq (Sum.inl i)).symm
  have second (i : Outside X) := (congrFun blockEq (Sum.inr i)).symm
  simp only [Q, sub_mulVec, smul_mulVec, one_mulVec, eq_sub_iff_add_eq]
  constructor
  · intro h; exact ⟨funext (fun i => (first i).symm.trans (congrFun h i)),
      funext (fun i => (second i).symm.trans (congrFun h i))⟩
  · rintro ⟨h, k⟩; funext i; by_cases hi : i ∈ X
    · exact (first ⟨i, hi⟩).trans (congrFun h ⟨i, hi⟩)
    · exact (second ⟨i, hi⟩).trans (congrFun k ⟨i, hi⟩)

private def restriction : E G μ →ₗ[ℝ] (X → ℝ) where
  toFun v := v.val ∘ Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable abbrev R := (Q G μ X)⁻¹ * B G X

private lemma lift_eq (unit : IsUnit (Q G μ X).det) (v : E G μ) :
    R G μ X *ᵥ (v.val ∘ Subtype.val) = v.val ∘ Subtype.val := by
  rw [← mulVec_mulVec, ((blocks G μ X _).mp v.prop).2, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ unit, one_mulVec]

private lemma restrict_injective (unit : IsUnit (Q G μ X).det) :
    Function.Injective (restriction G μ X) := by
  intro v w h; change v.val ∘ (Subtype.val : X → V) = w.val ∘ Subtype.val at h
  have out := lift_eq G μ X unit v; rw [h, lift_eq G μ X unit w] at out
  apply Subtype.ext; funext i; by_cases hi : i ∈ X
  · exact congrFun h ⟨i, hi⟩
  · exact (congrFun out ⟨i, hi⟩).symm

private def glue (x : X → ℝ) (y : Outside X → ℝ) (i : V) := if h : i ∈ X then x ⟨i, h⟩ else y ⟨i, h⟩

private lemma equations (unit : IsUnit (Q G μ X).det) :
    Function.Surjective (restriction G μ X) ↔ μ • 1 - A G X = (B G X)ᵀ * R G μ X := by
  constructor
  · intro surj; ext i j; obtain ⟨v, hv⟩ := surj (Pi.single j 1)
    change v.val ∘ (Subtype.val : X → V) = _ at hv
    have eq := ((blocks G μ X _).mp v.prop).1
    rw [← lift_eq G μ X unit v, hv, mulVec_mulVec, mulVec_single_one, mulVec_single_one] at eq
    have f := congrFun eq i
    change A G X i j + ((B G X)ᵀ * R G μ X) i j = μ * (Pi.single j 1 : X → ℝ) i at f
    change μ * (1 : Matrix X X ℝ) i j - A G X i j = _
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using
      (show μ * (Pi.single j 1 : X → ℝ) i - A G X i j = ((B G X)ᵀ * R G μ X) i j by
        linarith only [f])
  · intro schur x
    let y := R G μ X *ᵥ x
    let v := glue X x y
    have left : v ∘ (Subtype.val : X → V) = x := by ext i; simp [v, glue, i.prop]
    have right : v ∘ (Subtype.val : Outside X → V) = y := by ext i; simp [v, glue, i.prop]
    refine ⟨⟨v,(blocks G μ X v).mpr ?_⟩, left⟩; rw [left, right]
    have h := congrArg (fun m : Matrix X X ℝ => m *ᵥ x) schur
    simp only [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at h
    refine ⟨?_, ?_⟩
    · dsimp only [y, R]; rw [← mulVec_mulVec]; exact (sub_eq_iff_eq_add'.mp h).symm
    · change _ = Q G μ X *ᵥ (R G μ X *ᵥ x)
      rw [← mulVec_mulVec x (Q G μ X)⁻¹, mulVec_mulVec _ (Q G μ X),
        Matrix.mul_nonsing_inv _ unit, one_mulVec]

/-- **Star complement reconstruction theorem.**
In a finite simple graph, let $A_X$ and $C$ be the adjacency matrices induced inside and
outside a vertex set $X$. Let $B$ have rows outside $X$ and columns in $X$, with entries
indicating adjacency. Then $X$ is a star set for $\mu$ exactly when $\mu I-C$ is invertible
and $\mu I-A_X=B^T(\mu I-C)^{-1}B$.

Sources:
- M. N. Ellingham, [*Basic subgraphs and graph spectra*, Theorem 1.1(ii), p. 250, and Corollary 2.1(ii), p. 252](https://ajc.maths.uq.edu.au/download/8/ocr-ajc-v8-p247.pdf#page=4), using the opposite sign for the shifted adjacency matrix.
- Rowlinson and Tayfeh-Rezaie, [*Star complements in regular graphs*, Theorem 1.2 (1), p. 2](https://storre.stir.ac.uk/bitstream/1893/18507/1/RegSurveyVer4.pdf#page=4), citing Cvetković, Rowlinson and Simić, *Spectral Generalizations of Line Graphs*, Theorem 5.1.7, and crediting the 1993 Schur-complement argument independently to Ellingham and Rowlinson. -/
public theorem isSpectralStarSet_iff_reconstruction : G.IsSpectralStarSet μ X ↔
    let A := G.adjMatrix ℝ
    let B := A.submatrix (Subtype.val : {i : V // i ∉ X} → V) (Subtype.val : X → V)
    let Q := μ • (1 : Matrix {i : V // i ∉ X} {i : V // i ∉ X} ℝ) -
      A.submatrix Subtype.val Subtype.val
    IsUnit Q.det ∧ μ • 1 - A.submatrix (Subtype.val : X → V) Subtype.val = Bᵀ * Q⁻¹ * B := by
  change (_ ∧ _) ↔ _ ∧ _; rw [Matrix.mul_assoc]; constructor
  · rintro ⟨dim, unit⟩; refine ⟨unit,(equations G μ X unit).mp ?_⟩
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
      (restrict_injective G μ X unit)
    simpa using dim
  · rintro ⟨unit, eq⟩; refine ⟨?_, unit⟩
    have e := LinearEquiv.ofBijective _
      ⟨restrict_injective G μ X unit,(equations G μ X unit).mpr eq⟩
    simpa using e.finrank_eq


private lemma gram_eq (star : G.IsSpectralStarSet μ X) :
    μ • 1 - A G X = (B G X)ᵀ * (Q G μ X)⁻¹ * B G X :=
  ((G.isSpectralStarSet_iff_reconstruction μ X).mp star).2

/-- **Eigenvectors reconstructed from their star-set coordinates.**
Suppose $X$ is a star set for $\mu$ in a finite simple graph. Restriction to $X$ identifies
the adjacency eigenspace at $\mu$ linearly with all real functions on $X$. For values $x$ on
$X$, the other coordinates are $(\mu I-C)^{-1}Bx$, where $C$ is the adjacency block outside
$X$ and $B$ is the adjacency block from outside rows to inside columns.

Source: Rowlinson and Tayfeh-Rezaie, [*Star complements in regular graphs*, Theorem 1.2, p. 2](https://storre.stir.ac.uk/bitstream/1893/18507/1/RegSurveyVer4.pdf#page=4), including its eigenspace formula. -/
public noncomputable def spectralStarEquiv (star : G.IsSpectralStarSet μ X) :
    Module.End.eigenspace (G.adjMatrix ℝ).mulVecLin μ ≃ₗ[ℝ] (X → ℝ) :=
  LinearEquiv.ofBijective (restriction G μ X) ⟨restrict_injective G μ X star.2,
    (equations G μ X star.2).mpr ((gram_eq G μ X star).trans (Matrix.mul_assoc ..))⟩

/-- **Star coordinates and their unique extension.**
For a star set $X$ at $\mu$, the forward isomorphism restricts vectors to $X$. Its inverse
extends any coordinate vector $x$ on $X$ by $(\mu I-C)^{-1}Bx$ off $X$. Here $C$ is the
outside adjacency matrix and the columns of $B$ indicate the outside neighbors of $X$.

Source: Rowlinson and Tayfeh-Rezaie, [*Star complements in regular graphs*, Theorem 1.2, p. 2](https://storre.stir.ac.uk/bitstream/1893/18507/1/RegSurveyVer4.pdf#page=4), including its eigenspace formula. -/
public theorem spectralStarEquiv_coordinates (star : G.IsSpectralStarSet μ X) :
    let e := G.spectralStarEquiv μ X star
    let A := G.adjMatrix ℝ
    let B := A.submatrix (Subtype.val : {v : V // v ∉ X} → V) (Subtype.val : X → V)
    let Q := μ • (1 : Matrix {v : V // v ∉ X} {v : V // v ∉ X} ℝ) -
      A.submatrix Subtype.val Subtype.val
    (∀ v i, e v i = v.val i) ∧ ∀ x, (e.symm x).val ∘ Subtype.val = Q⁻¹ *ᵥ (B *ᵥ x) := by
  refine ⟨fun _ _ => rfl, fun x => ?_⟩
  let e := G.spectralStarEquiv μ X star
  have hit : (e.symm x).val ∘ (Subtype.val : X → V) = x := e.apply_symm_apply x
  have eq := lift_eq G μ X star.2 (e.symm x); rw [hit, ← mulVec_mulVec] at eq; exact eq.symm

/-- **Uniqueness of a labeled star-complement completion.**
Two finite simple graphs on the same vertices with the same star set for the same parameter
coincide if all edges incident with outside vertices agree. No edges within the star set
need be specified.

Sources:
- M. N. Ellingham, [*Basic subgraphs and graph spectra*, discussion after Corollary 2.1, p. 252](https://ajc.maths.uq.edu.au/download/8/ocr-ajc-v8-p247.pdf#page=6), reconstructing all missing adjacencies.
- Rowlinson and Tayfeh-Rezaie, [*Star complements in regular graphs*, paragraph following Theorem 1.2, p. 2](https://storre.stir.ac.uk/bitstream/1893/18507/1/RegSurveyVer4.pdf#page=4). -/
public theorem eq_of_spectralStarSet (H : SimpleGraph V) [DecidableRel H.Adj]
    (g : G.IsSpectralStarSet μ X) (h : H.IsSpectralStarSet μ X)
    (agree : ∀ i ∉ X, ∀ j, G.Adj i j ↔ H.Adj i j) : G = H := by
  have base (i : Outside X) (j : V) : G.adjMatrix ℝ i j = H.adjMatrix ℝ i j := by
    simp only [adjMatrix_apply, agree _ i.prop]
  have b : B G X = B H X := by ext i j; exact base i j
  have c : C G X = C H X := by ext i j; exact base i j
  have eq := gram_eq G μ X g; dsimp only [Q] at eq; rw [b, c, ← gram_eq H μ X h] at eq
  have inner := sub_right_injective eq
  ext i j; by_cases hi : i ∈ X <;> by_cases hj : j ∈ X
  · have val := congrFun (congrFun inner ⟨i, hi⟩) ⟨j, hj⟩
    change G.adjMatrix ℝ i j = H.adjMatrix ℝ i j at val
    by_cases a : G.Adj i j <;> by_cases k : H.Adj i j <;> simp_all [adjMatrix_apply]
  · simpa only [adj_comm] using agree j hj i
  · exact agree i hi j
  · exact agree i hi j

/-- **Star complement neighborhoods distinguish the deleted vertices.**
For an eigenvalue other than zero or minus one, every star vertex has a nonempty neighborhood
in the complement, and no two such neighborhoods agree. If the complement has $t$ vertices,
the star set therefore has at most $2^t-1$ vertices.

Sources:
- M. N. Ellingham, [*Basic subgraphs and graph spectra*, Lemma 2.2(i) and its proof, p. 253](https://ajc.maths.uq.edu.au/download/8/ocr-ajc-v8-p247.pdf#page=7), giving the bound in terms of the rank of the shifted matrix.
- Rowlinson and Tayfeh-Rezaie, [*Star complements in regular graphs*, Proposition 1.3(ii), p. 3](https://storre.stir.ac.uk/bitstream/1893/18507/1/RegSurveyVer4.pdf#page=5), citing Cvetković, Rowlinson and Simić, *Eigenspaces of Graphs*, Theorem 7.6.2. -/
public theorem spectralStarSet_neighborhoods (star : G.IsSpectralStarSet μ X)
    (nz : μ ≠ 0) (nm : μ ≠ -1) :
    let hood (i : X) := Finset.univ.filter (fun j : {v : V // v ∉ X} => G.Adj j i)
    (∀ i, (hood i).Nonempty) ∧ Function.Injective hood ∧
      X.card + 1 ≤ 2 ^ (Fintype.card V - X.card) := by
  classical
  let hood (i : X) := Finset.univ.filter (fun j : Outside X => G.Adj j i)
  have eq := gram_eq G μ X star
  let M := (B G X)ᵀ * (Q G μ X)⁻¹
  have diag (i : X) : M.row i ⬝ᵥ (B G X).col i = μ := by
    have v := congrFun (congrFun eq i) i
    simpa [M, A, Matrix.mul_apply, Matrix.row, Matrix.col, dotProduct] using v.symm
  have nonempty (i : X) : (hood i).Nonempty := by
    by_contra! bad
    have zero : (B G X).col i = 0 := by funext j; simpa [B, Matrix.col, adjMatrix_apply] using
      (show ¬G.Adj j i from fun a => by
        have : j ∈ hood i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a⟩
        simp [bad] at this)
    have v := diag i; rw [zero, dotProduct_zero] at v; exact nz v.symm
  have inj : Function.Injective hood := by
    intro i j same; by_contra ne
    have col : (B G X).col i = (B G X).col j := by
      funext k; have mem : k ∈ hood i ↔ k ∈ hood j := same ▸ Iff.rfl
      change (if G.Adj k i then (1 : ℝ) else 0) = (if G.Adj k j then 1 else 0)
      exact if_congr (by simpa [hood] using mem) rfl rfl
    have val := congrFun (congrFun eq i) j
    change (μ • (1 : Matrix X X ℝ) - A G X) i j = M.row i ⬝ᵥ (B G X).col j at val
    rw [← col, diag] at val; by_cases a : G.Adj i j <;>
      simp [ne, A, adjMatrix_apply, a] at val <;> tauto
  refine ⟨nonempty, inj, ?_⟩
  let f : X → {t : Finset (Outside X) // t ≠ ∅} := fun i => ⟨hood i,(nonempty i).ne_empty⟩
  have le := Fintype.card_le_of_injective f (fun i j h => inj (congrArg Subtype.val h))
  have card : Fintype.card (Outside X) = Fintype.card V - X.card := by
    simp
  have all := Fintype.card_subtype_compl (fun t : Finset (Outside X) => t = ∅)
  simp [all, Fintype.card_finset, card] at le
  have pos : 0 < 2 ^ (Fintype.card V - X.card) := pow_pos (by decide) _
  omega


private lemma nonzero_principal (M : Matrix V V ℝ) (herm : M.IsHermitian) :
    ∃ s : Finset V, s.card = M.rank ∧ (M.submatrix (Subtype.val : s → V) Subtype.val).det ≠ 0 := by
  classical
  have count : M.charpoly.rootMultiplicity 0 = Fintype.card V - M.rank := by
    rw [← Polynomial.count_roots, herm.roots_charpoly_eq_eigenvalues,
      herm.rank_eq_card_non_zero_eigs]
    simp only [Multiset.count_map, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
      ← Finset.filter_val, ← Finset.card_def]
    rw [Fintype.card_subtype_compl]; simp [Fintype.card_subtype, eq_comm]
    have := Finset.card_le_univ (Finset.univ.filter (fun a => 0 = herm.eigenvalues a)); omega
  have nz : M.charpoly.coeff (Fintype.card V - M.rank) ≠ 0 := by
    rw [← count, Polynomial.rootMultiplicity_eq_natTrailingDegree']
    simpa using M.charpoly_monic.ne_zero
  rw [M.charpoly_coeff_eq_sum_minors _ M.rank_le_card_width] at nz
  obtain ⟨s, hs, minor⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul nz)
  exact ⟨s,(Finset.mem_powersetCard.mp hs).2, minor⟩

/-- **Existence of a star complement.**
Every finite simple graph has a star set for each real parameter $\mu$. Its complement has
as many vertices as the rank of the shifted adjacency matrix. If $\mu$ is not an eigenvalue,
the whole graph is the complement and the star set is empty.

Sources:
- M. N. Ellingham, [*Basic subgraphs and graph spectra*, Theorem 1.1(i) and the following paragraph, p. 250](https://ajc.maths.uq.edu.au/download/8/ocr-ajc-v8-p247.pdf#page=4), applying the full-rank principal-submatrix result to the shifted graph matrix.
- Rowlinson and Tayfeh-Rezaie, [*Star complements in regular graphs*, §1 before Theorem 1.1, p. 1](https://storre.stir.ac.uk/bitstream/1893/18507/1/RegSurveyVer4.pdf#page=3), giving existence for an eigenvalue. -/
public theorem exists_spectralStarSet : ∃ X : Finset V, G.IsSpectralStarSet μ X := by
  classical
  let M := μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ
  have herm : M.IsHermitian := (isHermitian_one.smul (show IsSelfAdjoint μ from rfl)).sub
    (Matrix.isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix)
  obtain ⟨s, hs, minor⟩ := nonzero_principal M herm
  have ker : M.mulVecLin.ker = E G μ := by
    ext v; rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
    change (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ v = _ ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]; exact eq_comm
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [ker, Module.finrank_pi] at dim
  change M.rank + finrank ℝ (E G μ) = Fintype.card V at dim
  refine ⟨sᶜ, ?_, ?_⟩
  · change finrank ℝ (E G μ) = sᶜ.card; rw [Finset.card_compl, hs]; omega
  · let e : Outside sᶜ ≃ s := Equiv.subtypeEquivRight (fun _ => by simp)
    have mat : Q G μ sᶜ = (M.submatrix (Subtype.val : s → V) Subtype.val).submatrix e e := by
      ext i j; change μ * (1 : Matrix (Outside sᶜ) (Outside sᶜ) ℝ) i j - G.adjMatrix ℝ i j =
        μ * (1 : Matrix V V ℝ) i.val j.val - G.adjMatrix ℝ i j
      simp [Matrix.one_apply, Subtype.ext_iff]
    change IsUnit (Q G μ sᶜ).det; rw [mat, det_submatrix_equiv_self]
    exact isUnit_iff_ne_zero.mpr minor


open Classical in
/-- **Compatibility criterion for a unique labeled star completion.**
Fix the outside adjacency matrix $C$ and the columns of $B$ indicating the outside neighbors
of the labeled vertices in $X$. Exactly one choice of edges inside $X$ makes it a star set
for $\mu$ if and only if $Q=\mu I-C$ is invertible and $B^TQ^{-1}B$ has diagonal $\mu$ and
off-diagonal entries in $\{0,-1\}$. A minus one forces an edge and a zero forbids it.

Sources:
- M. N. Ellingham, [*Basic subgraphs and graph spectra*, Corollary 2.1 and the ensuing compatibility conditions, p. 252](https://ajc.maths.uq.edu.au/download/8/ocr-ajc-v8-p247.pdf#page=6), giving necessity, sufficiency and the missing adjacencies with the opposite sign convention.
- Rowlinson and Tayfeh-Rezaie, [*Star complements in regular graphs*, Theorem 1.2 and (1)–(3), pp. 2–3](https://storre.stir.ac.uk/bitstream/1893/18507/1/RegSurveyVer4.pdf#page=4), for the signs used here. -/
public theorem existsUnique_spectralStarCompletion_iff :
    (∃! H : SimpleGraph V, H.IsSpectralStarSet μ X ∧
      ∀ i ∉ X, ∀ j, H.Adj i j ↔ G.Adj i j) ↔
    let A := G.adjMatrix ℝ
    let b := A.submatrix (Subtype.val : {i : V // i ∉ X} → V) (Subtype.val : X → V)
    let q := μ • (1 : Matrix {i : V // i ∉ X} {i : V // i ∉ X} ℝ) -
      A.submatrix Subtype.val Subtype.val
    let t := bᵀ * q⁻¹ * b
    IsUnit q.det ∧ (∀ i, t i i = μ) ∧ (∀ i j, i ≠ j → t i j = -1 ∨ t i j = 0) := by
  classical
  let t := (B G X)ᵀ * (Q G μ X)⁻¹ * B G X
  have same (H : SimpleGraph V) [DecidableRel H.Adj]
      (h : ∀ i ∉ X, ∀ j, H.Adj i j ↔ G.Adj i j) : B H X = B G X ∧ Q H μ X = Q G μ X := by
    have val (i : Outside X) (j : V) : H.adjMatrix ℝ i j = G.adjMatrix ℝ i j := by
      simp only [adjMatrix_apply, h _ i.prop]
    exact ⟨by ext i j; exact val i j, by dsimp only [Q]; congr 1; ext i j; exact val i j⟩
  change _ ↔ IsUnit (Q G μ X).det ∧ (∀ i, t i i = μ) ∧ _
  constructor
  · rintro ⟨H, ⟨s, a⟩, _⟩; obtain ⟨b, q⟩ := same H a
    have eq := gram_eq H μ X s; rw [b, q] at eq
    refine ⟨q ▸ s.2, fun i => ?_, fun i j ne => ?_⟩
    · have v := congrFun (congrFun eq i) i; simpa [A, t] using v.symm
    · have v := congrFun (congrFun eq i) j
      by_cases adj : H.Adj i j
      · left; simpa [A, Matrix.one_apply, ne, adjMatrix_apply, adj, t] using v.symm
      · right; simpa [A, Matrix.one_apply, ne, adjMatrix_apply, adj, t] using v.symm
  · rintro ⟨unit, diag, off⟩
    change ∀ i j, i ≠ j → t i j = -1 ∨ t i j = 0 at off
    have cs : (C G X).IsSymm := (G.isSymm_adjMatrix (α := ℝ)).submatrix _
    have qs : (Q G μ X).IsSymm := (Matrix.isSymm_one.smul μ).sub cs
    have ts : t.IsSymm := by
      change ((B G X)ᵀ * (Q G μ X)⁻¹ * B G X)ᵀ = _
      rw [transpose_mul, transpose_mul, transpose_transpose, qs.inv.eq, ← Matrix.mul_assoc]
    let H : SimpleGraph V := {
      Adj i j := if hi : i ∈ X then if hj : j ∈ X then i ≠ j ∧ t ⟨i, hi⟩ ⟨j, hj⟩ = -1
        else G.Adj i j else G.Adj i j
      symm := by
        constructor; intro i j h
        by_cases hi : i ∈ X <;> by_cases hj : j ∈ X <;> simp only [hi, hj, ↓reduceDIte] at h ⊢
        · exact ⟨Ne.symm h.1, (ts.apply ..).trans h.2⟩
        all_goals exact h.symm
      loopless := by constructor; intro i; by_cases hi : i ∈ X <;> simp [hi] }
    let _ : DecidableRel H.Adj := fun i j => Classical.propDecidable (H.Adj i j)
    have agrees (i) (hi : i ∉ X) (j) : H.Adj i j ↔ G.Adj i j := by simp [H, hi]
    obtain ⟨b, q⟩ := same H agrees
    have star : H.IsSpectralStarSet μ X := by
      apply (H.isSpectralStarSet_iff_reconstruction μ X).mpr
      change IsUnit (Q H μ X).det ∧ μ • 1 - A H X = (B H X)ᵀ * (Q H μ X)⁻¹ * B H X
      rw [b, q]; refine ⟨unit, ?_⟩; ext i j
      change μ * (1 : Matrix X X ℝ) i j - H.adjMatrix ℝ i j = t i j
      by_cases eq : i = j
      · subst j; rw [diag]; simp
      · have ne : i.val ≠ j.val := fun h => eq (Subtype.ext h)
        rcases off i j eq with n | z
        · simp [eq, adjMatrix_apply, H, i.prop, j.prop, ne, n]
        · simp [eq, adjMatrix_apply, H, i.prop, j.prop, ne, z]
    exact ⟨H, ⟨star, agrees⟩, fun K k => eq_of_spectralStarSet K μ X H k.1 star
      (fun i hi j => (k.2 i hi j).trans (agrees i hi j).symm)⟩

end SimpleGraph
