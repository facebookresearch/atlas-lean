/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.FivePointLaplacian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# The discrete Dirichlet matrix of the five-point Laplacian

The negative of the scaled stencil is the restriction of the closed mesh's graph Laplacian
to its interior vertices. The graph energy proves positive definiteness of this restriction.
-/

public section

open Matrix
open scoped BigOperators

namespace MathlibExt.Analysis.Numerical.FivePointLaplacian

private def meshEquiv (N : ℕ) (hN : 2 ≤ N) :
    Fin (N - 1) × Fin (N - 1) ≃ ↥(interiorMesh N) where
  toFun p := ⟨((p.2.val : ℤ) + 1, (p.1.val : ℤ) + 1), by
    have hx := p.2.isLt
    have hy := p.1.isLt
    apply (mem_interiorMesh_iff N _).mpr
    dsimp only
    omega⟩
  invFun p := (⟨(p.val.2 - 1).toNat, by
    have h := (mem_interiorMesh_iff N p.val).mp p.property
    omega⟩, ⟨(p.val.1 - 1).toNat, by
    have h := (mem_interiorMesh_iff N p.val).mp p.property
    omega⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  right_inv p := by
    have h := (mem_interiorMesh_iff N p.val).mp p.property
    apply Subtype.ext
    apply Prod.ext <;> dsimp only <;> omega

private def rowMajor (N : ℕ) (hN : 2 ≤ N) :
    Fin ((N - 1) ^ 2) ≃ ↥(interiorMesh N) :=
  (finCongr (pow_two (N - 1))).trans (finProdFinEquiv.symm.trans (meshEquiv N hN))

private theorem rowMajor_val (N : ℕ) (hN : 2 ≤ N) (i : Fin ((N - 1) ^ 2)) :
    (rowMajor N hN i).val = (((i.val % (N - 1) : ℕ) : ℤ) + 1,
      ((i.val / (N - 1) : ℕ) : ℤ) + 1) := rfl

private def center {N : ℕ} (p : ↥(interiorMesh N)) : ↥(closedMesh N) :=
  ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inl p.property)⟩

private def east {N : ℕ} (p : ↥(interiorMesh N)) : ↥(closedMesh N) :=
  ⟨(p.val.1 + 1, p.val.2), horizontal_mem p 1 (by decide) (by decide)⟩

private def west {N : ℕ} (p : ↥(interiorMesh N)) : ↥(closedMesh N) :=
  ⟨(p.val.1 + (-1), p.val.2), horizontal_mem p (-1) (by decide) (by decide)⟩

private def north {N : ℕ} (p : ↥(interiorMesh N)) : ↥(closedMesh N) :=
  ⟨(p.val.1, p.val.2 + 1), vertical_mem p 1 (by decide) (by decide)⟩

private def south {N : ℕ} (p : ↥(interiorMesh N)) : ↥(closedMesh N) :=
  ⟨(p.val.1, p.val.2 + (-1)), vertical_mem p (-1) (by decide) (by decide)⟩

private def neighbors {N : ℕ} (p : ↥(interiorMesh N)) : Finset ↥(closedMesh N) :=
  {east p, west p, north p, south p}

private def meshGraph (N : ℕ) : SimpleGraph ↥(closedMesh N) where
  Adj p q := q.val = (p.val.1 + 1, p.val.2) ∨ q.val = (p.val.1 + (-1), p.val.2) ∨
    q.val = (p.val.1, p.val.2 + 1) ∨ q.val = (p.val.1, p.val.2 + (-1))
  symm := by
    constructor
    intro p q h
    simp only [Prod.ext_iff] at h ⊢
    omega
  loopless := by
    constructor
    intro p
    simp only [Prod.ext_iff]
    omega

private instance meshGraphDecidable (N : ℕ) : DecidableRel (meshGraph N).Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private theorem neighborFinset_center {N : ℕ} (p : ↥(interiorMesh N)) :
    (meshGraph N).neighborFinset (center p) = neighbors p := by
  ext q
  rw [SimpleGraph.mem_neighborFinset]
  simp only [meshGraph, center, neighbors,
    Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj, east, west, north, south]

private theorem neighbors_distinct {N : ℕ} (p : ↥(interiorMesh N)) :
    east p ∉ ({west p, north p, south p} : Finset _) ∧
      west p ∉ ({north p, south p} : Finset _) ∧ north p ∉ ({south p} : Finset _) := by
  have h₁ : east p ∉ ({west p, north p, south p} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj,
      east, west, north, south, Prod.mk.injEq]
    omega
  have h₂ : west p ∉ ({north p, south p} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj,
      west, north, south, Prod.mk.injEq]
    omega
  have h₃ : north p ∉ ({south p} : Finset _) := by
    simp only [Finset.mem_singleton, ← Subtype.val_inj, north, south, Prod.mk.injEq]
    omega
  exact ⟨h₁, h₂, h₃⟩

private theorem neighbors_card {N : ℕ} (p : ↥(interiorMesh N)) :
    (neighbors p).card = 4 := by
  obtain ⟨h₁, h₂, h₃⟩ := neighbors_distinct p
  simp [neighbors, Finset.card_insert_of_notMem, h₁, h₂, h₃]

private theorem neighbor_sum {N : ℕ} (p : ↥(interiorMesh N)) (v : ↥(closedMesh N) → ℝ) :
    ∑ q ∈ (meshGraph N).neighborFinset (center p), v q =
      v (east p) + v (west p) + v (north p) + v (south p) := by
  rw [neighborFinset_center]
  obtain ⟨h₁, h₂, h₃⟩ := neighbors_distinct p
  simp [neighbors, Finset.sum_insert, h₁, h₂, h₃, add_assoc]

private theorem stencil_eq_graph {N : ℕ} (p : ↥(interiorMesh N)) (v : ↥(closedMesh N) → ℝ) :
    fivePointLaplacian N v p =
      -((meshGraph N).lapMatrix ℝ *ᵥ v) (center p) / (1 / (N : ℝ)) ^ 2 := by
  rw [SimpleGraph.lapMatrix_mulVec_apply, neighbor_sum, ← SimpleGraph.card_neighborFinset_eq_degree,
    neighborFinset_center, neighbors_card]
  rw [fivePointLaplacian_apply]
  simp only [Nat.cast_ofNat, neg_sub]
  rfl


private def closedIndex {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N)) :
    Fin k ↪ ↥(closedMesh N) where
  toFun i := center (e i)
  inj' := fun _ _ h => e.injective (Subtype.ext
    (congrArg (fun q : ↥(closedMesh N) => q.val) h))

open Classical in
private noncomputable def dirichletMatrix {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N)) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => fivePointLaplacian N (fun q => if q.val = (e j).val then 1 else 0) (e i)

private noncomputable def scale (N : ℕ) : ℝ := ((1 / (N : ℝ)) ^ 2)⁻¹

private theorem scale_pos {N : ℕ} (hN : 2 ≤ N) : 0 < scale N := by
  have h : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  dsimp [scale]
  positivity

open Classical in
private theorem neg_dirichletMatrix {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N)) :
    -dirichletMatrix e = scale N • ((meshGraph N).lapMatrix ℝ).submatrix
      (closedIndex e) (closedIndex e) := by
  ext i j
  have hq (q : ↥(closedMesh N)) : q.val = (e j).val ↔ q = closedIndex e j := by
    rw [← Subtype.val_inj]
    rfl
  simp only [dirichletMatrix, Matrix.neg_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    smul_eq_mul, stencil_eq_graph, neg_div, neg_neg, scale]
  change (((meshGraph N).lapMatrix ℝ *ᵥ
    (fun q => if q.val = (e j).val then (1 : ℝ) else 0)) (closedIndex e i)) / _ = _
  simp only [Matrix.mulVec, dotProduct, hq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact div_eq_inv_mul _ _

private theorem dirichletMatrix_support {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N))
    {i j : Fin k} (h : dirichletMatrix e i j ≠ 0) :
    closedIndex e j ∈ insert (closedIndex e i) (neighbors (e i)) := by
  by_contra hmem
  have hne : closedIndex e i ≠ closedIndex e j := by
    intro he
    exact hmem (Finset.mem_insert.mpr (Or.inl he.symm))
  have hna : ¬ (meshGraph N).Adj (closedIndex e i) (closedIndex e j) := by
    intro ha
    apply hmem
    apply Finset.mem_insert_of_mem
    rw [← neighborFinset_center]
    exact ((meshGraph N).mem_neighborFinset (v := closedIndex e i) (closedIndex e j)).mpr ha
  have hzero : (meshGraph N).lapMatrix ℝ (closedIndex e i) (closedIndex e j) = 0 := by
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hne, hna]
  have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M i j) (neg_dirichletMatrix e)
  apply h
  simpa [hzero] using he

private theorem dirichletMatrix_card {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N)) (i : Fin k) :
    (Finset.univ.filter (fun j => dirichletMatrix e i j ≠ 0)).card ≤ 5 := by
  let S := insert (closedIndex e i) (neighbors (e i))
  have hc : (Finset.univ.filter (fun j => dirichletMatrix e i j ≠ 0)).card ≤ S.card :=
    Finset.card_le_card_of_injOn (closedIndex e)
      (fun _ h => dirichletMatrix_support e (Finset.mem_filter.mp h).2)
      (closedIndex e).injective.injOn
  exact hc.trans ((Finset.card_insert_le _ _).trans_eq (by rw [neighbors_card]))

private theorem dirichletMatrix_block_zero (N : ℕ) (hN : 2 ≤ N) (i j : Fin ((N - 1) ^ 2))
    (h : i.val / (N - 1) + 1 < j.val / (N - 1) ∨
      j.val / (N - 1) + 1 < i.val / (N - 1)) :
    dirichletMatrix (rowMajor N hN) i j = 0 := by
  by_contra hn
  have hm := dirichletMatrix_support (rowMajor N hN) hn
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj] at hm
  change (rowMajor N hN j).val = (rowMajor N hN i).val ∨
    (rowMajor N hN j).val = ((rowMajor N hN i).val.1 + 1, (rowMajor N hN i).val.2) ∨
    (rowMajor N hN j).val = ((rowMajor N hN i).val.1 + (-1), (rowMajor N hN i).val.2) ∨
    (rowMajor N hN j).val = ((rowMajor N hN i).val.1, (rowMajor N hN i).val.2 + 1) ∨
    (rowMajor N hN j).val = ((rowMajor N hN i).val.1, (rowMajor N hN i).val.2 + (-1)) at hm
  simp only [rowMajor_val, Prod.mk.injEq] at hm
  omega


private theorem sum_on_embedding {α β : Type*} [Fintype α] [Fintype β]
    (c : α ↪ β) (f : β → ℝ) (hf : ∀ q, q ∉ Set.range c → f q = 0) :
    ∑ q, f q = ∑ i, f (c i) := by
  classical
  calc
    ∑ q, f q = ∑ q ∈ Finset.univ.map c, f q := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro q _ hq
      apply hf q
      rintro ⟨i, rfl⟩
      exact hq (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    _ = ∑ i, f (c i) := Finset.sum_map _ _ _

private noncomputable def zeroExtend {α β : Type*} (c : α ↪ β) (x : α → ℝ) (q : β) : ℝ :=
  Function.extend c x (fun _ => 0) q

private theorem zeroExtend_apply {α β : Type*} (c : α ↪ β) (x : α → ℝ) (i : α) :
    zeroExtend c x (c i) = x i :=
  c.injective.extend_apply x (fun _ => 0) i

private theorem zeroExtend_eq_zero {α β : Type*} (c : α ↪ β) (x : α → ℝ) {q : β}
    (hq : q ∉ Set.range c) : zeroExtend c x q = 0 :=
  Function.extend_apply' x (fun _ => 0) q hq

private theorem mulVec_submatrix_zeroExtend {α β : Type*} [Fintype α] [Fintype β]
    (c : α ↪ β) (L : Matrix β β ℝ) (x : α → ℝ) (i : α) :
    (L.submatrix c c *ᵥ x) i = (L *ᵥ zeroExtend c x) (c i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [sum_on_embedding c _ (fun q hq => by rw [zeroExtend_eq_zero c x hq, mul_zero])]
  simp only [zeroExtend_apply]

private theorem mem_range_closedIndex_iff {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N))
    (q : ↥(closedMesh N)) : q ∈ Set.range (closedIndex e) ↔ q.val ∈ interiorMesh N := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro h
    refine ⟨e.symm ⟨q.val, h⟩, Subtype.ext ?_⟩
    change (e (e.symm ⟨q.val, h⟩)).val = q.val
    rw [e.apply_symm_apply]

private theorem not_mem_interior_of_boundary {N : ℕ} {p : ℤ × ℤ}
    (h : p ∈ boundaryMesh N) : p ∉ interiorMesh N := by
  rw [mem_boundaryMesh_iff] at h
  rw [mem_interiorMesh_iff]
  omega

-- A vector constant along every mesh edge and zero on the boundary vanishes at every
-- interior vertex: descend the horizontal coordinate until the left boundary.
private theorem zero_of_boundary_of_eq_along_edges {N : ℕ} (v : ↥(closedMesh N) → ℝ)
    (hb : ∀ q : ↥(closedMesh N), q.val ∈ boundaryMesh N → v q = 0)
    (ha : ∀ q r, (meshGraph N).Adj q r → v q = v r)
    (p : ↥(interiorMesh N)) : v (center p) = 0 := by
  obtain ⟨hx, hx', hy, hy'⟩ := (mem_interiorMesh_iff N p.val).mp p.property
  have row (m : ℕ) (hm : (m : ℤ) ≤ (N : ℤ) - 1) (q : ↥(closedMesh N))
      (hq : q.val = ((m : ℤ), p.val.2)) : v q = 0 := by
    induction m generalizing q with
    | zero =>
      apply hb q
      rw [hq, mem_boundaryMesh_iff]
      exact Or.inl ⟨Or.inl rfl, hy, hy'⟩
    | succ m ih =>
      let r : ↥(interiorMesh N) := ⟨((m + 1 : ℕ), p.val.2), by
        apply (mem_interiorMesh_iff N _).mpr
        dsimp only
        omega⟩
      have hqr : q = center r := Subtype.ext hq
      have hw : (west r).val = ((m : ℤ), p.val.2) := by
        apply Prod.ext
        · change ((m + 1 : ℕ) : ℤ) + (-1) = (m : ℤ)
          omega
        · rfl
      have hadj : (meshGraph N).Adj q (west r) := by
        rw [hqr]
        exact Or.inr (Or.inl rfl)
      exact (ha q (west r) hadj).trans (ih (by omega) (west r) hw)
  apply row p.val.1.toNat (by omega) (center p)
  apply Prod.ext
  · change p.val.1 = (p.val.1.toNat : ℤ)
    omega
  · rfl

private theorem dirichletMatrix_symm {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N)) :
    (dirichletMatrix e).IsSymm := by
  rw [← Matrix.isSymm_neg_iff, neg_dirichletMatrix]
  exact (((meshGraph N).isSymm_lapMatrix ℝ).submatrix (closedIndex e)).smul (scale N)

private theorem dirichletMatrix_neg_posDef {N k : ℕ} (hN : 2 ≤ N)
    (e : Fin k ≃ ↥(interiorMesh N)) : (-dirichletMatrix e).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.isSymm_neg_iff]
    exact dirichletMatrix_symm e
  intro x hx
  let c := closedIndex e
  let L := (meshGraph N).lapMatrix ℝ
  let v := zeroExtend c x
  have hn : 0 ≤ v ⬝ᵥ (L *ᵥ v) := by
    simpa only [star_trivial] using
      ((meshGraph N).posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg v
  have hp : 0 < v ⬝ᵥ (L *ᵥ v) := by
    apply lt_of_le_of_ne' hn
    intro hz
    have hz' : L.toLinearMap₂' ℝ v v = 0 := by
      rw [Matrix.toLinearMap₂'_apply', hz]
    have ha := ((meshGraph N).lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_adj ℝ v).mp hz'
    have hvanish (q : ↥(closedMesh N)) (hq : q.val ∈ boundaryMesh N) : v q = 0 :=
      zeroExtend_eq_zero c x (fun h => not_mem_interior_of_boundary hq
        ((mem_range_closedIndex_iff e q).mp h))
    apply hx
    funext i
    exact (zeroExtend_apply c x i).symm.trans
      (zero_of_boundary_of_eq_along_edges v hvanish ha (e i))
  have he : x ⬝ᵥ (L.submatrix c c *ᵥ x) = v ⬝ᵥ (L *ᵥ v) := by
    simp only [dotProduct, mulVec_submatrix_zeroExtend]
    calc
      ∑ i, x i * (L *ᵥ v) (c i) = ∑ i, v (c i) * (L *ᵥ v) (c i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [show v (c i) = x i from zeroExtend_apply c x i]
      _ = ∑ q, v q * (L *ᵥ v) q := by
        symm
        apply sum_on_embedding c
        intro q hq
        have hv : v q = 0 := zeroExtend_eq_zero c x hq
        rw [hv, zero_mul]
  rw [star_trivial, neg_dirichletMatrix, Matrix.smul_mulVec, dotProduct_smul]
  change 0 < scale N * (x ⬝ᵥ (L.submatrix c c *ᵥ x))
  rw [he]
  exact mul_pos (scale_pos hN) hp

private theorem dirichletMatrix_mulVec {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N))
    (x : Fin k → ℝ) (i : Fin k) :
    (dirichletMatrix e *ᵥ x) i = fivePointLaplacian N (zeroExtend (closedIndex e) x) (e i) := by
  have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => (M *ᵥ x) i) (neg_dirichletMatrix e)
  simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, mulVec_submatrix_zeroExtend] at he
  rw [stencil_eq_graph]
  calc
    (dirichletMatrix e *ᵥ x) i =
        -(scale N * ((meshGraph N).lapMatrix ℝ *ᵥ zeroExtend (closedIndex e) x)
          (closedIndex e i)) := by rw [← he, neg_neg]
    _ = _ := by
      let a := ((meshGraph N).lapMatrix ℝ *ᵥ zeroExtend (closedIndex e) x) (center (e i))
      change -(scale N * a) = -a / (1 / (N : ℝ)) ^ 2
      unfold scale
      ring


private theorem stencil_add (N : ℕ) (v w : ↥(closedMesh N) → ℝ) (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (v + w) p = fivePointLaplacian N v p + fivePointLaplacian N w p := by
  simp only [stencil_eq_graph, Matrix.mulVec_add, Pi.add_apply, neg_add, add_div]

open Classical in
private theorem dirichlet_solution_iff {N k : ℕ} (e : Fin k ≃ ↥(interiorMesh N))
    (f : ↥(interiorMesh N) → ℝ) (g : ↥(boundaryMesh N) → ℝ) (u : ↥(closedMesh N) → ℝ) :
    let b : ↥(closedMesh N) → ℝ :=
      fun q => if hq : q.val ∈ boundaryMesh N then g ⟨q.val, hq⟩ else 0
    IsDiscreteDirichletSolution N f g u ↔
      (∀ p : ↥(boundaryMesh N),
        u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p) ∧
      dirichletMatrix e *ᵥ (fun j => u (closedIndex e j)) =
        fun i => f (e i) - fivePointLaplacian N b (e i) := by
  let b : ↥(closedMesh N) → ℝ :=
    fun q => if hq : q.val ∈ boundaryMesh N then g ⟨q.val, hq⟩ else 0
  let x : Fin k → ℝ := fun i => u (closedIndex e i)
  let v := zeroExtend (closedIndex e) x
  let boundaryOK := ∀ p : ↥(boundaryMesh N),
    u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p
  have hsplit (hb : boundaryOK) : u = v + b := by
    funext q
    by_cases hq : q.val ∈ boundaryMesh N
    · have hv : v q = 0 := zeroExtend_eq_zero (closedIndex e) x (fun h =>
        not_mem_interior_of_boundary hq ((mem_range_closedIndex_iff e q).mp h))
      have hu : u q = g ⟨q.val, hq⟩ := hb ⟨q.val, hq⟩
      change u q = v q + b q
      simpa [hv, b, hq] using hu
    · have hi : q.val ∈ interiorMesh N :=
        ((mem_closedMesh_iff N q.val).mp q.property).resolve_right hq
      obtain ⟨i, hi⟩ := (mem_range_closedIndex_iff e q).mpr hi
      change u q = v q + b q
      have hz : b q = 0 := by simp [b, hq]
      rw [hz, add_zero, ← hi]
      exact (zeroExtend_apply (closedIndex e) x i).symm
  have hst (hb : boundaryOK) (i : Fin k) :
      fivePointLaplacian N u (e i) = (dirichletMatrix e *ᵥ x) i +
        fivePointLaplacian N b (e i) := by
    calc
      fivePointLaplacian N u (e i) = fivePointLaplacian N (v + b) (e i) :=
        congrArg (fun w => fivePointLaplacian N w (e i)) (hsplit hb)
      _ = _ := by rw [stencil_add, dirichletMatrix_mulVec]
  change IsDiscreteDirichletSolution N f g u ↔ boundaryOK ∧
    dirichletMatrix e *ᵥ x = fun i => f (e i) - fivePointLaplacian N b (e i)
  rw [isDiscreteDirichletSolution_iff]
  constructor
  · rintro ⟨hi, hb⟩
    refine ⟨hb, ?_⟩
    funext i
    exact eq_sub_of_add_eq ((hst hb i).symm.trans (hi (e i)))
  · rintro ⟨hb, hm⟩
    refine ⟨fun p => ?_, hb⟩
    obtain ⟨i, rfl⟩ := e.surjective p
    rw [hst hb i, congrFun hm i, sub_add_cancel]

open Classical in
/-- **The five-point Laplacian and its discrete Dirichlet matrix.** For `N ≥ 2`,
the existing meshes represent points `(m / N, n / N)` of the unit square with
mesh width `h = 1 / N`; the boundary mesh excludes the four corners. The existing
`fivePointLaplacian` adds the four axial neighbor values, subtracts four times
the center value, and divides by `h²`, the sum of the second differences in
the two coordinate directions.

There is a row-by-row enumeration `e` of the interior mesh, with the horizontal
coordinate varying fastest. Applying the stencil to each interior coordinate
function, zero on the boundary, gives a matrix `A` with `(N - 1)^2` rows and
columns. It is symmetric and negative definite, vanishes outside the three
adjacent block diagonals of block size `N - 1`, and has at most five nonzero
entries per row. Here negative definiteness is expressed as `(-A).PosDef`.
For arbitrary interior forcing `f`, boundary data `g`, and closed-mesh function
`u`, the discrete Dirichlet problem is exactly the boundary condition together
with this matrix system for the interior values. The boundary-only extension
`b` contributes `fivePointLaplacian N b` with a minus sign on the right-hand side.

Source: D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential
Equations*, University of Minnesota, MATH 8445–8446, 2017–2018 version, last
modified 22 March 2018, Chapter 2, Section 1: the meshes, problem (2.2),
five-point stencil, and matrix properties,
https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf. -/
theorem exists_rowMajor_dirichletMatrix (N : ℕ) (hN : 2 ≤ N) :
    ∃ e : Fin ((N - 1) ^ 2) ≃ ↥(interiorMesh N),
      (∀ i, (e i).val =
        (((i.val % (N - 1) : ℕ) : ℤ) + 1,
          ((i.val / (N - 1) : ℕ) : ℤ) + 1)) ∧
      (let A : Matrix (Fin ((N - 1) ^ 2)) (Fin ((N - 1) ^ 2)) ℝ :=
        fun i j => fivePointLaplacian N
          (fun q => if q.val = (e j).val then 1 else 0) (e i)
       A.IsSymm ∧ (-A).PosDef ∧
        (∀ i j : Fin ((N - 1) ^ 2),
          i.val / (N - 1) + 1 < j.val / (N - 1) ∨
            j.val / (N - 1) + 1 < i.val / (N - 1) → A i j = 0) ∧
        (∀ i, (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ 5) ∧
        (∀ (f : ↥(interiorMesh N) → ℝ) (g : ↥(boundaryMesh N) → ℝ)
            (u : ↥(closedMesh N) → ℝ),
          let b : ↥(closedMesh N) → ℝ :=
            fun q => if hq : q.val ∈ boundaryMesh N then g ⟨q.val, hq⟩ else 0
          IsDiscreteDirichletSolution N f g u ↔
            (∀ p : ↥(boundaryMesh N),
              u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p) ∧
            A.mulVec
              (fun j => u ⟨(e j).val,
                (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩) =
              fun i => f (e i) - fivePointLaplacian N b (e i))) := by
  let e := rowMajor N hN
  exact ⟨e, rowMajor_val N hN, dirichletMatrix_symm e,
    dirichletMatrix_neg_posDef hN e, dirichletMatrix_block_zero N hN,
    dirichletMatrix_card e, dirichlet_solution_iff e⟩

end MathlibExt.Analysis.Numerical.FivePointLaplacian
