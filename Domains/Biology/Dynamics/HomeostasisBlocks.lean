/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.Block
public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import Mathlib.Order.Extension.Linear
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Analysis.Calculus.Deriv.Mul
public import MathlibExt.LinearAlgebra.Matrix.SparseGenericDeterminant
public import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The structural determinant and its homeostasis blocks

Symbolic entries are independent variables, not the numerical derivatives at one
particular equilibrium. A matching of nonzero positions makes the structural determinant
nonzero. Moving a matching onto the diagonal then separates the strongly connected
components. Independent row and column permutations can contribute a sign.
-/

@[expose] public section

open Matrix Finset Relation
open scoped BigOperators

namespace InputOutputNetwork

/-- The symbolic matrix of a zero pattern has a separate indeterminate in each permitted
position and a zero in every other position. The row is the target and the column the source.

Sources: Lin, Antoneli and Wang, *Automated Classification of Homeostasis Structure in
Input-Output Networks*, §2.1, paragraph after Definition 2.5, doi:10.1007/s11538-026-01679-3. -/
noncomputable def patternMatrix {ι : Type*} (allowed : ι → ι → Prop) :
    Matrix ι ι (MvPolynomial (ι × ι) ℝ) := by
  classical exact of fun i j ↦ if allowed i j then MvPolynomial.X (i, j) else 0

/-- A structural determinant is nonzero precisely when the allowed positions contain a
permutation transversal (one allowed entry in every row and every column).

Sources: Lin, Antoneli and Wang, §2.1, paragraph after Definition 2.5; the exact
transversal criterion here follows from determinant expansion and specialization. -/
theorem pattern_det_ne_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (allowed : ι → ι → Prop) :
    (patternMatrix allowed).det ≠ 0 ↔ ∃ σ : Equiv.Perm ι, ∀ j, allowed (σ j) j := by
  classical
  constructor
  · contrapose!
    intro h
    rw [det_apply]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    obtain ⟨j, hj⟩ := h σ
    rw [Finset.prod_eq_zero (f := fun i ↦ patternMatrix allowed (σ i) i) (mem_univ j)
      (by simp [patternMatrix, hj]), smul_zero]
  · rintro ⟨σ, hσ⟩ hz
    let M := (1 : Matrix ι ι ℝ).submatrix id σ
    let ev := MvPolynomial.eval (fun p : ι × ι ↦ M p.1 p.2)
    have hm : ev.mapMatrix (patternMatrix allowed) = M := by
      ext i j
      by_cases h : allowed i j
      · simp [ev, patternMatrix, h]
      · have hij : i ≠ σ j := fun e ↦ h (e ▸ hσ j)
        simp [ev, patternMatrix, h, M, Matrix.one_apply, hij]
    have hd := congrArg Matrix.det hm
    rw [← RingHom.map_det, hz, map_zero] at hd
    have hs : (Equiv.Perm.sign σ : ℝ) ≠ 0 :=
      ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom ℝ)).ne_zero
    exact hs (by simpa [M, det_permute'] using hd.symm)

private theorem exits_of_reachable {ι : Type*} {r : ι → ι → Prop} {a b : ι}
    (h : ReflTransGen r a b) (s : Finset ι) (ha : a ∈ s) (hb : b ∉ s) :
    ∃ u ∈ s, ∃ v ∉ s, r u v := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail u v _ huv ih =>
    by_cases hu : u ∈ s
    · exact ⟨u, hu, v, hb, huv⟩
    · exact ih hu

/-- If the input reaches the output and all self-couplings are permitted, the symbolic
homeostasis determinant is not the zero polynomial. In particular this applies to a core
network. Self-couplings need only be available in the pattern, not nonzero at equilibrium.

Sources: Lin, Antoneli and Wang, §2.1, immediately after Definition 2.5, citing Madeira
and Antoneli, Appendix B. The weaker reachability hypothesis follows here by Hall's theorem. -/
theorem core_homeostasis_det_ne_zero {n : ℕ} (edge : Fin (n + 2) → Fin (n + 2) → Prop)
    (loops : ∀ i, edge i i) (path : ReflTransGen edge 0 (Fin.last (n + 1))) :
    (patternMatrix (fun i j : Fin (n + 1) ↦ edge j.castSucc i.succ)).det ≠ 0 := by
  classical
  let N (j : Fin (n + 1)) := univ.filter (fun i : Fin (n + 1) ↦ edge j.castSucc i.succ)
  apply (pattern_det_ne_zero_iff _).2
  suffices hall : ∀ s : Finset (Fin (n + 1)), s.card ≤ (s.biUnion N).card by
    obtain ⟨f, hf, h⟩ := (all_card_le_biUnion_card_iff_existsInjective' N).1 hall
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
      fun j ↦ (mem_filter.mp (h j)).2⟩
  intro s
  let C := s.image Fin.castSucc
  let B := (s.biUnion N).image Fin.succ
  have hmem {u v} (hu : u ∈ C) (hv : v ≠ 0) (he : edge u v) : v ∈ B := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hv
    exact mem_image.mpr ⟨i, mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨mem_univ _, he⟩⟩, rfl⟩
  have hCB : C.card ≤ B.card := by
    by_cases h0 : 0 ∈ C
    · have hlast : Fin.last (n + 1) ∉ C := by
        rintro hv
        obtain ⟨j, _, hj⟩ := mem_image.mp hv
        exact (Fin.castSucc_lt_last j).ne hj
      obtain ⟨u, hu, v, hv, huv⟩ := exits_of_reachable path C h0 hlast
      have hv0 : v ≠ 0 := fun e ↦ hv (e.symm ▸ h0)
      have hvB := hmem hu hv0 huv
      have hsub : insert v (C.erase 0) ⊆ B := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hvB
        · exact hmem (mem_erase.mp hz).2 (mem_erase.mp hz).1 (loops z)
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem (fun h ↦ hv (mem_of_mem_erase h)), card_erase_add_one h0] at hcard
      exact hcard
    · exact card_le_card fun z hz ↦ hmem hz (fun e ↦ h0 (e ▸ hz)) (loops z)
  simpa only [C, B, card_image_of_injective _ (Fin.castSucc_injective _),
    card_image_of_injective _ (Fin.succ_injective _)] using hCB

/-- Nonzero off-diagonal entries give directed steps from row to column after aligning a
transversal.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.5. -/
private def stepRel {ι R : Type*} [Zero R] (A : Matrix ι ι R) (i j : ι) : Prop :=
  i ≠ j ∧ A i j ≠ 0

/-- For a square matrix whose rows and columns are identified by a matching, label an index
by all indices that reach it in the nonzero support. Equal labels are the strongly connected
components. The linear extension of inclusion only chooses an order among unrelated blocks.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5 (Frobenius–König
block form); the labels implement the reachability order. -/
noncomputable def blockLabel {ι R : Type*} [Fintype ι] [Zero R] (A : Matrix ι ι R) (i : ι) :
    LinearExtension (Finset ι) := by
  classical exact toLinearExtension (univ.filter fun j ↦
    ReflTransGen (fun u v ↦ u ≠ v ∧ A u v ≠ 0) j i)

private theorem label_mono {ι R : Type*} [Fintype ι] [Zero R] {A : Matrix ι ι R} {i j : ι}
    (h : ReflTransGen (stepRel A) i j) : blockLabel A i ≤ blockLabel A j := by
  classical
  have hs {x y} (hxy : ReflTransGen (stepRel A) x y) :
      (univ.filter fun k ↦ ReflTransGen (stepRel A) k x) ⊆
        (univ.filter fun k ↦ ReflTransGen (stepRel A) k y) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2.trans hxy⟩
  exact toLinearExtension.monotone (hs h)

private theorem label_eq_iff {ι R : Type*} [Fintype ι] [Zero R] {A : Matrix ι ι R} {i j : ι} :
    blockLabel A i = blockLabel A j ↔
      ReflTransGen (stepRel A) i j ∧ ReflTransGen (stepRel A) j i := by
  classical
  constructor
  · intro h
    change (univ.filter fun k ↦ ReflTransGen (stepRel A) k i) =
      (univ.filter fun k ↦ ReflTransGen (stepRel A) k j) at h
    have mem (k : ι) : ReflTransGen (stepRel A) k i ↔ ReflTransGen (stepRel A) k j := by
      simpa using (Finset.ext_iff.mp h k)
    exact ⟨(mem i).mp .refl, (mem j).mpr .refl⟩
  · rintro ⟨h, h'⟩
    exact le_antisymm (label_mono h) (label_mono h')

private theorem blocks_triangular {ι R : Type*} [Fintype ι] [Zero R] (A : Matrix ι ι R) :
    A.BlockTriangular (blockLabel A) := by
  intro i j hij
  by_contra hn
  have hne : i ≠ j := fun e ↦ (e ▸ hij).false
  exact hij.not_ge (label_mono (.single ⟨hne, hn⟩))

private theorem lift_path {ι R : Type*} [Fintype ι] [Zero R] {A : Matrix ι ι R}
    {k : LinearExtension (Finset ι)} {i j : ι} (hi : blockLabel A i = k)
    (p : ReflTransGen (stepRel A) i j) (hj : blockLabel A j = k) :
    ReflTransGen (stepRel (A.toSquareBlock (blockLabel A) k)) ⟨i, hi⟩ ⟨j, hj⟩ := by
  induction p with
  | refl => exact .refl
  | @tail u v p huv ih =>
    have h₁ := label_mono p
    have h₂ := label_mono (ReflTransGen.single huv)
    rw [hi] at h₁
    rw [hj] at h₂
    have hu := le_antisymm h₂ h₁
    exact (ih hu).tail ⟨fun h ↦ huv.1 (congrArg Subtype.val h), huv.2⟩

/-- After matching the columns to rows by `σ` and reindexing the rows accordingly, the
support components form an upper triangular decomposition with support-irreducible diagonal
blocks. The product of their determinants is the original determinant times the row sign.
The decomposition works for any row permutation; a transversal gives nonzero diagonal entries.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5 (block form).
The sign records the unsorted row and column orders explicitly. -/
theorem homeostasisBlocks {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Matrix ι ι R) (σ : Equiv.Perm ι) :
    let A := H.submatrix σ id
    let b := blockLabel A
    A.BlockTriangular b ∧ (∀ k, MetaMathlibExt.Matrix.IsSupportIrreducible (A.toSquareBlock b k)) ∧
      (Equiv.Perm.sign σ : R) * H.det = ∏ k ∈ univ.image b, (A.toSquareBlock b k).det := by
  dsimp only
  let A := H.submatrix σ id
  refine ⟨blocks_triangular A, ?_, (det_permute σ H).symm.trans (blocks_triangular A).det⟩
  intro k i j
  exact lift_path i.property ((label_eq_iff.mp (i.property.trans j.property.symm)).1) j.property

/-- Evaluating the formal partial derivatives at a numerical matrix respecting the zero
pattern gives its actual determinant, even if some allowed partials vanish at this point.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.5, equations (1.11)–(1.12). -/
theorem eval_pattern_det {ι : Type*} [Fintype ι] [DecidableEq ι] (allowed : ι → ι → Prop)
    (M : Matrix ι ι ℝ) (h : ∀ i j, ¬allowed i j → M i j = 0) :
    MvPolynomial.eval (fun p : ι × ι ↦ M p.1 p.2) (patternMatrix allowed).det = M.det := by
  classical
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases ha : allowed i j
  · simp [patternMatrix, ha]
  · simp [patternMatrix, ha, h i j ha]

/-- Align any transversal of the symbolic homeostasis matrix with the diagonal. The
nonempty diagonal blocks of the resulting component order have irreducible determinants.
Their multiset of determinants agrees, up to order and multiplication by units, with every
irreducible factorization of the original determinant.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.5, Theorem 1.11 and equation (1.12). -/
theorem unique_homeostasis_factors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (allowed : ι → ι → Prop) (σ : Equiv.Perm ι) (hσ : ∀ j, allowed (σ j) j) :
    let H := patternMatrix allowed
    let A := H.submatrix σ id
    let b := blockLabel A
    let factors := (univ.image b).val.map (fun k ↦ (A.toSquareBlock b k).det)
    (∀ f ∈ factors, Irreducible f) ∧ Associated factors.prod H.det ∧
      ∀ g : Multiset _, (∀ f ∈ g, Irreducible f) → Associated g.prod H.det →
        Multiset.Rel Associated factors g := by
  classical
  dsimp only
  let H := patternMatrix allowed
  let A := H.submatrix σ id
  let b := blockLabel A
  let factors := (univ.image b).val.map (fun k ↦ (A.toSquareBlock b k).det)
  have hirr : ∀ f ∈ factors, Irreducible f := by
    intro f hf
    obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hf
    obtain ⟨i, _, hi⟩ := mem_image.mp hk
    let I := {a // b a = k}
    let _ : Nonempty I := ⟨⟨i, hi⟩⟩
    let e : I × I ↪ ι × ι :=
      ⟨fun p ↦ (σ p.1.val, p.2.val), fun _ _ eq ↦ Prod.ext
        (Subtype.ext (σ.injective (congrArg Prod.fst eq))) (Subtype.ext (congrArg Prod.snd eq))⟩
    apply MetaMathlibExt.Matrix.irreducible_det_of_generic_support e
    · intro i j
      change patternMatrix allowed (σ i.val) j.val = 0 ∨ _
      by_cases h : allowed (σ i.val) j.val
      · right
        change patternMatrix allowed (σ i.val) j.val = MvPolynomial.X (σ i.val, j.val)
        simp [patternMatrix, h]
      · exact Or.inl (by simp [patternMatrix, h])
    · intro j
      change patternMatrix allowed (σ j.val) j.val ≠ 0
      simp [patternMatrix, hσ]
    · exact (homeostasisBlocks H σ).2.1 k
  have hassoc : Associated factors.prod H.det := by
    change Associated (∏ k ∈ univ.image b, (A.toSquareBlock b k).det) H.det
    rw [← (homeostasisBlocks H σ).2.2]
    exact associated_unit_mul_left _ _ ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom _))
  exact ⟨hirr, hassoc, fun g hg ht ↦ UniqueFactorizationMonoid.factors_unique hirr hg
    (hassoc.trans ht.symm)⟩

/-- The subnetwork of a block consists of the row and column nodes of its nonzero entries
and, between distinct such nodes, exactly the corresponding column-to-row arrows.
The pair records its vertex set and its arrow relation, in that order.

Sources: Wang, Huang, Antoneli and Golubitsky, §1.6, Definition 1.14. -/
def blockSubnetwork {ι V κ : Type*} (row col : ι → V) (allowed : ι → ι → Prop)
    (b : ι → κ) (k : κ) : Set V × (V → V → Prop) :=
  ({v | ∃ i j, b i = k ∧ b j = k ∧ allowed i j ∧ (v = row i ∨ v = col j)},
   fun u v ↦ u ≠ v ∧ ∃ i j, b i = k ∧ b j = k ∧ allowed i j ∧ u = col j ∧ v = row i)

/-- Each block of size `d` has either `d` self-couplings (appendage) or `d − 1`
(structural). Rows omit the input; every column node except the input has its self-coupling,
whose row block is no later than its column block in an upper triangular ordering.
The number of self-couplings is the cardinality of the intersection of its row and column
node sets. The statement uses `s + 1 = d`, avoiding truncated subtraction for an empty block.

Sources: Wang, Huang, Antoneli and Golubitsky, Definition 1.13 and Theorem 4.4. -/
theorem block_selfCoupling_dichotomy {ι V κ : Type*} [Fintype ι] [DecidableEq V] [LinearOrder κ]
    (row col : ι ↪ V) (input : V) (b : ι → κ) (k : κ)
    (hrow : ∀ i, row i ≠ input) (hself : ∀ j, col j ≠ input → ∃ i, row i = col j ∧ b i ≤ b j) :
    let S := univ.filter (fun i ↦ b i = k)
    let count := ((S.image row) ∩ (S.image col)).card
    count = S.card ∨ count + 1 = S.card := by
  classical
  let S := univ.filter (fun i ↦ b i = k)
  let P := univ.filter (fun i ↦ b i ≤ k)
  have hcard : (P.image row).card = (P.image col).card :=
    (card_image_of_injective P row.injective).trans (card_image_of_injective P col.injective).symm
  have hle : (P.image col \ P.image row) ⊆ {input} := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    by_contra hn
    obtain ⟨i, he, hbi⟩ := hself j (by simpa using hn)
    exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨i, mem_filter.mpr
      ⟨mem_univ _, hbi.trans (mem_filter.mp hj).2⟩, he⟩)
  have hsub : S.image row \ S.image col ⊆ P.image row \ P.image col := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_sdiff.mp hv).1
    have hki := (mem_filter.mp hi).2
    apply mem_sdiff.mpr
    refine ⟨mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hki.le⟩, rfl⟩, ?_⟩
    rintro hc
    obtain ⟨j, hj, he⟩ := mem_image.mp hc
    by_cases hinput : col j = input
    · exact (hrow i (he.symm.trans hinput)).elim
    · obtain ⟨a, ha, hba⟩ := hself j hinput
      have heq := row.injective (ha.trans he)
      subst a
      exact (mem_sdiff.mp hv).2 (mem_image.mpr ⟨j, mem_filter.mpr
        ⟨mem_univ _, le_antisymm (mem_filter.mp hj).2 (hki ▸ hba)⟩, he⟩)
  have hdiff : (S.image row \ S.image col).card ≤ 1 := by
    apply (card_le_card hsub).trans
    rw [card_sdiff_comm hcard]
    simpa using card_le_card hle
  have h := card_sdiff_add_card_inter (S.image row) (S.image col)
  rw [card_image_of_injective _ row.injective] at h
  change (S.image row ∩ S.image col).card = S.card ∨ (S.image row ∩ S.image col).card + 1 = S.card
  omega

/-- At a simple zero of a finite product of differentiable scalar block determinants along
one input parameter, exactly one block determinant vanishes. The simplicity assumption
excludes simultaneous or tangential crossings rather than deducing transversality from the
mere existence of one parameter.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5 (generic single
block); the simple-zero criterion is derived here from the product rule. -/
theorem unique_block_of_simple_zero {κ : Type*} [Fintype κ] {g : κ → ℝ → ℝ} {t : ℝ}
    (hg : ∀ k, DifferentiableAt ℝ (g k) t) (hz : ∏ k, g k t = 0)
    (hs : deriv (fun x ↦ ∏ k, g k x) t ≠ 0) : ∃! k, g k t = 0 := by
  classical
  obtain ⟨k, _, hk⟩ := prod_eq_zero_iff.mp hz
  refine ⟨k, hk, ?_⟩
  intro j hj
  by_contra hne
  apply hs
  rw [deriv_fun_finsetProd (fun i _ ↦ hg i)]
  apply Finset.sum_eq_zero
  intro i _
  have hprod : ∏ a ∈ univ.erase i, g a t = 0 := by
    by_cases hik : k = i
    · subst i
      exact Finset.prod_eq_zero (mem_erase.mpr ⟨hne, mem_univ j⟩) hj
    · exact Finset.prod_eq_zero (mem_erase.mpr ⟨hik, mem_univ k⟩) hk
  simp [hprod]

/-- In the actual input–regulators–output indexing, the number of self-couplings in a
matched symbolic diagonal block equals its size or its size minus one. In the second case
the missing row and missing column account for its two distinct endpoints.

Sources: Wang, Huang, Antoneli and Golubitsky, Definition 1.13 and Theorem 4.4. -/
theorem homeostasisBlock_classes {n : ℕ} (edge : Fin (n + 2) → Fin (n + 2) → Prop)
    (loops : ∀ i, edge i i) (σ : Equiv.Perm (Fin (n + 1))) (k : LinearExtension (Finset _)) :
    let H := patternMatrix (fun i j : Fin (n + 1) ↦ edge j.castSucc i.succ)
    let b := blockLabel (H.submatrix σ id)
    let S := univ.filter (fun i ↦ b i = k)
    let count := (S.image (fun i ↦ (σ i).succ) ∩ S.image Fin.castSucc).card
    count = S.card ∨ count + 1 = S.card := by
  classical
  let A := (patternMatrix (fun i j : Fin (n + 1) ↦ edge j.castSucc i.succ)).submatrix σ id
  let row := σ.toEmbedding.trans (Fin.succEmb (n + 1))
  apply block_selfCoupling_dichotomy row Fin.castSuccEmb 0 (blockLabel A) k
    (fun i ↦ Fin.succ_ne_zero (σ i))
  intro j hj
  obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero hj
  refine ⟨σ.symm a, by simpa [row] using ha, ?_⟩
  apply le_of_not_gt
  intro h
  have hz := blocks_triangular A h
  change patternMatrix (fun u v : Fin (n + 1) ↦ edge v.castSucc u.succ) (σ (σ.symm a)) j = 0 at hz
  simp [patternMatrix, ha, loops] at hz

open Filter in
/-- Keep a singular block fixed in a matrix whose transversal has been moved onto the
main diagonal. Adding the same scalar to the other matched entries makes *every* other
block nonsingular, apart from finitely many scalar values. Thus even a simultaneous
vanishing can be approached by single-block vanishing without activating forbidden entries.

Sources: derived here from the block criterion of Wang, Huang, Antoneli and Golubitsky,
§1.5, Definition 1.12, using the characteristic polynomials of the other blocks. -/
theorem single_block_along_matched_diagonal {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Finite κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (b : ι → κ) (k : κ)
    (hk : (A.toSquareBlock b k).det = 0) : ∀ᶠ t : ℝ in cofinite, ∀ l,
      ((A + diagonal (fun i ↦ if b i = k then 0 else t)).toSquareBlock b l).det = 0 ↔ l = k := by
  classical
  apply eventually_all.mpr
  intro l
  by_cases hl : l = k
  · subst l
    apply Eventually.of_forall
    intro t
    have h : (A + diagonal (fun i ↦ if b i = k then 0 else t)).toSquareBlock b k =
        A.toSquareBlock b k := by
      ext i j
      simp [toSquareBlock_def, diagonal_apply, i.property]
    simp [h, hk]
  · let B := A.toSquareBlock b l
    filter_upwards [Polynomial.eventually_eval_ne_zero_cofinite (-B).charpoly_monic.ne_zero]
      with t ht
    have h : (A + diagonal (fun i ↦ if b i = k then 0 else t)).toSquareBlock b l =
        Matrix.scalar _ t - (-B) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [B, toSquareBlock_def, i.property, hl, Matrix.scalar_apply, add_comm]
      · have hne : i.val ≠ j.val := fun e ↦ hij (Subtype.ext e)
        simp [B, toSquareBlock_def, Matrix.scalar_apply, diagonal_apply, hij, hne]
    rw [Matrix.eval_charpoly] at ht
    rw [h]
    exact iff_of_false ht hl

open MeasureTheory in
/-- For a finite family of differentiable one-parameter block signals, for Lebesgue-almost
all vectors of independent constant offsets, every zero of their shifted product belongs
to exactly one factor. The exceptional set is independent of the input parameter: the
conclusion holds simultaneously for all real inputs.

Sources: Lin, Antoneli and Wang, §2.1, paragraph following Definition 2.5. This precise
notion of genericity in factor-value space is derived here by the null-image theorem. -/
theorem ae_unique_vanishing_block {κ : Type*} [Fintype κ] (g : κ → ℝ → ℝ)
    (hg : ∀ i, Differentiable ℝ (g i)) : ∀ᵐ c : κ → ℝ, ∀ t,
      (∏ i, (g i t - c i)) = 0 → ∃! i, g i t - c i = 0 := by
  classical
  have pair (i j : κ) : ∀ᵐ c : κ → ℝ, i ≠ j → ∀ t, g i t = c i → g j t ≠ c j := by
    by_cases hij : i = j
    · simp [hij]
    let Φ (v : κ → ℝ) (k : κ) := if k = i then g i (v i) else if k = j then g j (v i) else v k
    let P := {v : κ → ℝ | v j = 0}
    have hp : volume P = 0 := Measure.pi_eval_preimage_null (fun _ : κ ↦ volume)
      (i := j) (s := {0}) (measure_singleton (0 : ℝ))
    have hΦ : Differentiable ℝ Φ := by
      apply differentiable_pi.mpr
      intro k
      by_cases hi : k = i
      · simp only [Φ, ite_eq_left hi]
        fun_prop
      · by_cases hj : k = j
        · simp only [Φ, ite_eq_right hi, ite_eq_left hj]
          exact (hg j).comp (differentiable_apply i)
        · simp only [Φ, ite_eq_right hi, ite_eq_right hj]
          exact differentiable_apply k
    have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hΦ.differentiableOn hp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with c hc
    intro _ t hi hj
    apply hc
    let v := Function.update (Function.update c i t) j 0
    refine ⟨v, by simp [P, v], ?_⟩
    funext k
    by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp_all [Φ, v, Function.update_of_ne]
  have hall := ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (pair i)
  filter_upwards [hall] with c hc
  intro t hz
  obtain ⟨i, _, hi⟩ := prod_eq_zero_iff.mp hz
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hn
  exact hc j i hn t (sub_eq_zero.mp hj) (sub_eq_zero.mp hi)

end InputOutputNetwork
