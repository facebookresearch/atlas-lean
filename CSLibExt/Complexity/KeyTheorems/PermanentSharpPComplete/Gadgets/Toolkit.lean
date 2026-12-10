/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.GroupTheory.Perm.Option
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A permanent toolkit

We write `pm M = ∑ σ, ∏ i, M i (σ i)` for the permanent of a square matrix, read as a sum over
cycle covers of the weighted digraph with an edge `i → j` of weight `M i j`; it is the permanent
`Matrix.permanent` of the transpose. This file proves the elementary operations used by Valiant's
reduction:

* `pm` is invariant under reindexing, and under permuting rows;
* `pm` is additive and homogeneous in each row;
* the permanent of a block-triangular matrix is the product of the permanents of its diagonal
  blocks;
* a matrix in which a set of rows has all its nonzero entries in a smaller set of columns has
  permanent zero;
* **vertex elimination**: a vertex `x` whose only out-edges are a self-loop of weight `d` and one
  edge `x → q` of weight `w` can be removed, replacing column `q` by `d • col q + w • col x`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Equiv Finset Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]

/-- **Permanent in successor form.** For a square matrix `M`, the sum over all permutations `σ`
of `∏ i, M i (σ i)`. -/
def pm (M : Matrix ι ι R) : R := ∑ σ : Perm ι, ∏ i, M i (σ i)

/-- `pm M` is Mathlib's permanent of the transpose of `M`. -/
theorem pm_eq_permanent_transpose (M : Matrix ι ι R) : pm M = Mᵀ.permanent := rfl

/-- **Reindexing.** For an equivalence `e : κ ≃ ι`, the permanent of `M` composed with `e` on
both sides equals the permanent of `M`. -/
theorem pm_reindex (e : κ ≃ ι) (M : Matrix ι ι R) :
    pm (M.submatrix e e) = pm M := by
  unfold pm
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  refine Fintype.prod_equiv e _ _ fun a => ?_
  simp [Equiv.permCongr_apply]

/-- **Permuting rows.** For a permutation `τ`, the permanent of `M` with its rows permuted by `τ`
equals the permanent of `M`. -/
theorem pm_permute_rows (τ : Perm ι) (M : Matrix ι ι R) :
    pm (M.submatrix τ id) = pm M := by
  unfold pm
  refine Fintype.sum_equiv (Equiv.mulRight τ.symm) _ _ fun σ => ?_
  refine Fintype.prod_equiv τ _ _ fun a => ?_
  simp [Equiv.Perm.mul_apply]

theorem prod_updateRow (M : Matrix ι ι R) (r : ι) (x : ι → R) (σ : Perm ι) :
    ∏ i, M.updateRow r x i (σ i) = x (σ r) * ∏ i ∈ ({r} : Finset ι)ᶜ, M i (σ i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
  congr 1
  · simp
  · rw [show (Finset.univ.erase r) = ({r} : Finset ι)ᶜ by ext; simp]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Finset.mem_compl, Finset.mem_singleton] at hi
    simp [Matrix.updateRow_ne hi]

/-- **Additivity in a row.** -/
theorem pm_updateRow_add (M : Matrix ι ι R) (r : ι) (x y : ι → R) :
    pm (M.updateRow r (x + y)) = pm (M.updateRow r x) + pm (M.updateRow r y) := by
  unfold pm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [prod_updateRow, Pi.add_apply, add_mul]

/-- **Homogeneity in a row.** -/
theorem pm_updateRow_smul (M : Matrix ι ι R) (r : ι) (c : R) (x : ι → R) :
    pm (M.updateRow r (c • x)) = c * pm (M.updateRow r x) := by
  unfold pm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [prod_updateRow, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- **Expansion along one entry.** The permanent of `M` is the permanent with entry `(r, c)`
set to zero plus `M r c` times the permanent with row `r` replaced by the unit row at `c`. -/
theorem pm_expand_entry (M : Matrix ι ι R) (r c : ι) :
    pm M = pm (M.updateRow r (Function.update (M r) c 0)) +
      M r c * pm (M.updateRow r (Pi.single c 1)) := by
  rw [← pm_updateRow_smul, ← pm_updateRow_add]
  congr 1
  ext i j
  by_cases hi : i = r
  · subst hi
    by_cases hj : j = c
    · subst hj; simp
    · simp [hj]
  · simp [Matrix.updateRow_ne hi]

/-- **Block-triangular matrices.** -/
theorem pm_fromBlocks_zero₁₂ (A : Matrix ι ι R) (C : Matrix κ ι R) (D : Matrix κ κ R) :
    pm (Matrix.fromBlocks A 0 C D) = pm A * pm D := by
  classical
  unfold pm
  convert
    Eq.symm <|
      sum_subset (M := R) (subset_univ ((Perm.sumCongrHom ι κ).range : Set (Perm (ι ⊕ κ))).toFinset)
        ?_
  · simp_rw [sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_nbij (fun σ ↦ σ.fst.sumCongr σ.snd) ?_ ?_ ?_ ?_
    · intro σ₁₂ _
      rw [Set.mem_toFinset]
      exact ⟨σ₁₂, rfl⟩
    · intro σ₁ _ σ₂ _
      dsimp only
      intro h
      have h2 : ∀ x, Perm.sumCongr σ₁.fst σ₁.snd x = Perm.sumCongr σ₂.fst σ₂.snd x :=
        DFunLike.congr_fun h
      simp only [Sum.map_inr, Sum.map_inl, Perm.sumCongr_apply, Sum.forall, Sum.inl.injEq,
        Sum.inr.injEq] at h2
      ext x
      · exact h2.left x
      · exact h2.right x
    · intro σ hσ
      rw [mem_coe, Set.mem_toFinset] at hσ
      obtain ⟨σ₁₂, hσ₁₂⟩ := hσ
      use σ₁₂
      rw [← hσ₁₂]
      simp
    · simp only [forall_prop_of_true, Prod.forall, mem_univ]
      intro σ₁ σ₂
      rw [Fintype.prod_sum_type]
      simp_rw [Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, fromBlocks_apply₁₁,
        fromBlocks_apply₂₂]
  · rintro σ - hσn
    have h1 : ¬∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
      rw [Set.mem_toFinset] at hσn
      simpa only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using
        mt Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hσn
    obtain ⟨a, ha⟩ := not_forall.mp h1
    rcases hx : σ (Sum.inl a) with a2 | b
    · have hn := (not_exists.mp ha) a2
      exact absurd hx.symm hn
    · rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a))]
      rw [hx, fromBlocks_apply₁₂, Matrix.zero_apply]

/-- **Splitting along a set of vertices closed under out-edges.** If no edge leaves the set of
vertices satisfying `p`, the permanent is the product of the permanents of the two principal
submatrices. -/
theorem pm_split (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι R)
    (h : ∀ i j, p i → ¬ p j → M i j = 0) :
    pm M = pm (M.submatrix (Subtype.val : {i // p i} → ι) Subtype.val) *
      pm (M.submatrix (Subtype.val : {i // ¬ p i} → ι) Subtype.val) := by
  rw [← pm_reindex (Equiv.sumCompl p) M, ← pm_fromBlocks_zero₁₂ _
    (M.submatrix (Subtype.val : {i // ¬ p i} → ι) Subtype.val)]
  congr 1
  ext (a | a) (b | b)
  · rfl
  · exact h _ _ a.2 b.2
  · rfl
  · rfl

/-- **The identity matrix has permanent one.** -/
theorem pm_one : pm (1 : Matrix ι ι R) = 1 := by
  rw [pm_eq_permanent_transpose, Matrix.transpose_one, Matrix.permanent_one]

/-- **A matrix that is the identity outside a set.** If `M` agrees with the identity at every
entry in a row or a column outside `p`, its permanent is that of its principal submatrix on `p`. -/
theorem pm_eq_pm_subtype (p : ι → Prop) [DecidablePred p] (M : Matrix ι ι R)
    (h : ∀ i j, (¬ p i ∨ ¬ p j) → M i j = if i = j then 1 else 0) :
    pm M = pm (M.submatrix (Subtype.val : {i // p i} → ι) Subtype.val) := by
  rw [pm_split p M (fun i j hi hj => by
    rw [h i j (Or.inr hj), ite_eq_right_iff]; rintro rfl; exact absurd hi hj)]
  have : M.submatrix (Subtype.val : {i // ¬ p i} → ι) Subtype.val =
      (1 : Matrix {i // ¬ p i} {i // ¬ p i} R) := by
    ext a b
    rw [Matrix.submatrix_apply, h _ _ (Or.inl a.2), Matrix.one_apply]
    exact if_congr Subtype.ext_iff.symm rfl rfl
  rw [this, pm_one, mul_one]

/-- **Zero by counting.** If a finite set `S` of rows has all its nonzero entries in a set `T` of
columns with fewer elements, the permanent is zero. -/
theorem pm_eq_zero_of_card_lt (M : Matrix ι ι R) (S T : Finset ι) (hST : T.card < S.card)
    (h : ∀ i ∈ S, ∀ j ∉ T, M i j = 0) : pm M = 0 := by
  unfold pm
  refine Finset.sum_eq_zero fun σ _ => ?_
  have : ∃ i ∈ S, σ i ∉ T := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card_of_injOn σ hc (fun a _ b _ hab => σ.injective hab)
    omega
  obtain ⟨i, hi, hσ⟩ := this
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h i hi _ hσ)

theorem prod_ite_perm_eq (τ : Perm κ) (q : κ) (A B C : κ → R) (d w : R) :
    ∏ i, (if τ i = q then d * A i + w * B i else C i) =
      d * ∏ i, (if τ i = q then A i else C i) + w * ∏ i, (if τ i = q then B i else C i) := by
  have hi : ∀ i, τ i = q ↔ i = τ.symm q := fun i => by
    constructor <;> intro h <;> subst h <;> simp
  have h1 : ∀ f g : κ → R, ∏ i, (if τ i = q then f i else g i) =
      f (τ.symm q) * ∏ i ∈ ({τ.symm q} : Finset κ)ᶜ, g i := fun f g => by
    rw [Fintype.prod_eq_mul_prod_compl (τ.symm q)]
    simp only [Equiv.apply_symm_apply, ite_true]
    congr 1
    refine Finset.prod_congr rfl fun i hi' => ?_
    simp only [Finset.mem_compl, Finset.mem_singleton] at hi'
    rw [ite_eq_right_iff.2 (fun h => absurd ((hi i).1 h) hi')]
  rw [h1, h1, h1]
  ring

/-- **Vertex elimination over `Option`.** If the only out-edges of the vertex `none` are its
self-loop and an edge to `some q`, the permanent equals the permanent of the matrix on `κ`
obtained by deleting `none` and replacing column `q` by `M none none • col q + M none (some q) •
col none`. -/
theorem pm_option_elim (M : Matrix (Option κ) (Option κ) R) (q : κ)
    (hrow : ∀ j : κ, j ≠ q → M none (some j) = 0) :
    pm M = pm (Matrix.of fun i j : κ => if j = q then
      M none none * M (some i) (some q) + M none (some q) * M (some i) none
      else M (some i) (some j)) := by
  unfold pm
  rw [← Equiv.sum_comp Equiv.Perm.decomposeOption.symm, Fintype.sum_prod_type,
    Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  rw [Finset.sum_eq_zero (s := Finset.univ.erase q), add_zero, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Fintype.prod_option, Equiv.Perm.decomposeOption_symm_apply, Equiv.Perm.coe_mul,
      Function.comp_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some,
      Equiv.swap_self, Equiv.refl_apply, Equiv.swap_apply_left, Matrix.of_apply]
    refine Eq.trans ?_ (prod_ite_perm_eq τ q (fun i => M (some i) (some q))
      (fun i => M (some i) none) (fun i => M (some i) (some (τ i))) _ _).symm
    congr 2
    · refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [h]
      · rfl
    · refine Finset.prod_congr rfl fun i _ => ?_
      by_cases h : τ i = q
      · simp only [h, ↓reduceIte, Equiv.swap_apply_right]
      · simp only [h, ↓reduceIte]
        rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)]
  · intro j hj
    refine Finset.sum_eq_zero fun τ _ => ?_
    refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
    simp only [Equiv.Perm.decomposeOption_symm_apply, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.optionCongr_apply, Option.map_none, Equiv.swap_apply_left]
    exact hrow j (Finset.ne_of_mem_erase hj)

/-- **Vertex elimination in place.** Let `x ≠ q` be vertices such that the only out-edges of `x`
are its self-loop, of weight `d = M x x`, and the edge `x → q`, of weight `w = M x q`. Then the
permanent of `M` equals the permanent of the matrix that agrees with the identity in row and
column `x`, has column `q` replaced by `d • col q + w • col x` elsewhere, and agrees with `M`
elsewhere. -/
theorem pm_elim (M : Matrix ι ι R) (x q : ι) (hxq : x ≠ q)
    (hrow : ∀ j, j ≠ x → j ≠ q → M x j = 0) :
    pm M = pm (Matrix.of fun i j => if i = x ∨ j = x then (if i = j then 1 else 0) else
      if j = q then M x x * M i q + M x q * M i x else M i j) := by
  rw [← pm_reindex (Equiv.optionSubtypeNe x) M,
    pm_option_elim _ ⟨q, hxq.symm⟩ (fun j hj => by
      simp only [Matrix.submatrix_apply, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some]
      exact hrow j j.2 (fun h => hj (Subtype.ext h))),
    pm_eq_pm_subtype (· ≠ x) _ (fun i j hij => by
      simp only [Matrix.of_apply]
      have : i = x ∨ j = x := by tauto
      simp only [this, ↓reduceIte])]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have hij : ¬ ((i : ι) = x ∨ (j : ι) = x) := not_or.2 ⟨i.2, j.2⟩
  simp only [hij, ↓reduceIte, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some,
    Subtype.ext_iff]

/-- **Expansion along the row of `none`.** -/
theorem pm_option_expand (M : Matrix (Option κ) (Option κ) R) :
    pm M = M none none * pm (M.submatrix some some) + ∑ j : κ, M none (some j) *
      pm (Matrix.of fun i l : κ => if l = j then M (some i) none else M (some i) (some l)) := by
  unfold pm
  rw [← Equiv.sum_comp Equiv.Perm.decomposeOption.symm, Fintype.sum_prod_type,
    Fintype.sum_option]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp [Fintype.prod_option]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Fintype.prod_option, Equiv.Perm.decomposeOption_symm_apply, Equiv.Perm.coe_mul,
      Function.comp_apply, Equiv.optionCongr_apply, Option.map_none, Option.map_some,
      Equiv.swap_apply_left, Matrix.of_apply]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : τ i = j
    · simp only [h, ↓reduceIte, Equiv.swap_apply_right]
    · simp only [h, ↓reduceIte]
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simpa using h)]

/-- **Expansion along the first row**, for matrices indexed by `Fin (n + 1)`. -/
theorem pm_fin_expand {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    pm M = M 0 0 * pm (M.submatrix Fin.succ Fin.succ) + ∑ j : Fin n, M 0 j.succ *
      pm (Matrix.of fun i l : Fin n => if l = j then M i.succ 0 else M i.succ l.succ) := by
  rw [← pm_reindex (finSuccEquiv n).symm M, pm_option_expand]
  rfl

theorem pm_fin_zero (M : Matrix (Fin 0) (Fin 0) R) : pm M = 1 := by
  simp [pm]

/-- **Vertex elimination, entrywise form.** -/
theorem pm_elim_eq (M N : Matrix ι ι R) (x q : ι) (hxq : x ≠ q)
    (hrow : ∀ j, j ≠ x → j ≠ q → M x j = 0)
    (hN1 : ∀ i j, (i = x ∨ j = x) → N i j = if i = j then 1 else 0)
    (hN2 : ∀ i, i ≠ x → N i q = M x x * M i q + M x q * M i x)
    (hN3 : ∀ i j, i ≠ x → j ≠ x → j ≠ q → N i j = M i j) : pm M = pm N := by
  rw [pm_elim M x q hxq hrow]
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  by_cases h1 : i = x ∨ j = x
  · rw [ite_eq_left h1, hN1 i j h1]
  · rw [ite_eq_right h1]
    push Not at h1
    by_cases h2 : j = q
    · rw [ite_eq_left h2, h2, hN2 i h1.1]
    · rw [ite_eq_right h2, hN3 i j h1.1 h1.2 h2]

/-- **Transposition.** -/
theorem pm_transpose (M : Matrix ι ι R) : pm Mᵀ = pm M := by
  rw [pm_eq_permanent_transpose, pm_eq_permanent_transpose, Matrix.permanent_transpose]

/-- **Vertex elimination along a column, entrywise form.** Let `x ≠ p` be vertices such that the
only in-edges of `x` are its self-loop and the edge `p → x`. If `N` agrees with the identity in
row and column `x`, has row `p` equal to `M x x • row p + M p x • row x` outside column `x`, and
agrees with `M` elsewhere, then `pm M = pm N`. -/
theorem pm_elim_row_eq (M N : Matrix ι ι R) (x p : ι) (hxp : x ≠ p)
    (hcol : ∀ i, i ≠ x → i ≠ p → M i x = 0)
    (hN1 : ∀ i j, (i = x ∨ j = x) → N i j = if i = j then 1 else 0)
    (hN2 : ∀ j, j ≠ x → N p j = M x x * M p j + M p x * M x j)
    (hN3 : ∀ i j, i ≠ x → i ≠ p → j ≠ x → N i j = M i j) : pm M = pm N := by
  rw [← pm_transpose M, ← pm_transpose N]
  refine pm_elim_eq _ _ x p hxp (fun j hj hjp => hcol j hj hjp) (fun i j hij => ?_)
    (fun i hi => ?_) (fun i j hi hj hjp => hN3 j i hj hjp hi)
  · rw [Matrix.transpose_apply, hN1 j i hij.symm]
    by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  · simp only [Matrix.transpose_apply]
    rw [hN2 i hi]

/-- **Vertex elimination over `Option`, along a column.** If the only in-edges of the vertex
`none` are its self-loop and an edge from `some u`, the permanent equals that of the matrix on
`κ` with row `u` replaced by `M none none • row u + M (some u) none • row none`. -/
theorem pm_option_elim_col (M : Matrix (Option κ) (Option κ) R) (u : κ)
    (hcol : ∀ i : κ, i ≠ u → M (some i) none = 0) :
    pm M = pm (Matrix.of fun i j : κ => if i = u then
      M none none * M (some u) (some j) + M (some u) none * M none (some j)
      else M (some i) (some j)) := by
  rw [← pm_transpose M, pm_option_elim _ u (fun j hj => hcol j hj), ← pm_transpose]
  congr 1

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets
