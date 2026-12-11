/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.OrthogonalMatrixForm
public import MathlibExt.LinearAlgebra.Matrix.PlanarRotation

/-!
# Determinant and the block form of a real orthogonal matrix

In an orthonormal block basis, two negative eigenlines give a rotation through $\pi$.
Pairing these lines leaves at most one, and the determinant decides whether it is present.

## Main results

- `Matrix.exists_rotation_blocks_of_det_sign`: group the coordinates of an orthogonal matrix
  into planar rotations, fixed directions and at most one reflected direction.
-/

public section

namespace Matrix

open MetaMathlibExt.Matrix (planarRotation)

-- Equality after applying the same relabelling to the rows and columns.
private def Relabel {ι κ : Type*} (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) : Prop :=
  ∃ e : κ ≃ ι, A.submatrix e e = B

private lemma Relabel.trans {ι κ τ : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    {C : Matrix τ τ ℝ} (h : Relabel A B) (g : Relabel B C) : Relabel A C := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨f, rfl⟩ := g
  exact ⟨f.trans e, rfl⟩

private abbrev blocks {ι κ : Type*} (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) :=
  fromBlocks A 0 0 B

private lemma Relabel.blocks {ι κ ι' κ' : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    {A' : Matrix ι' ι' ℝ} {B' : Matrix κ' κ' ℝ} (h : Relabel A A') (g : Relabel B B') :
    Relabel (blocks A B) (blocks A' B') := by
  obtain ⟨e, rfl⟩ := h
  obtain ⟨f, rfl⟩ := g
  refine ⟨e.sumCongr f, ?_⟩
  ext (i | i) (j | j) <;> rfl

-- Separate the blocks picked by a predicate from the remaining blocks.
private lemma splitBlocks {ι : Type*} [DecidableEq ι] {d : ι → ℕ}
    (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ) (p : ι → Prop) :
    Relabel (blockDiagonal' R) (blocks
      (blockDiagonal' (fun i : {i // p i} ↦ R i.val))
      (blockDiagonal' (fun i : {i // ¬p i} ↦ R i.val))) := by
  classical
  let f := Equiv.sumCompl p
  let e := (Equiv.sumSigmaDistrib (fun i ↦ Fin (d (f i)))).symm.trans
    (Equiv.sigmaCongrLeft (β := fun i ↦ Fin (d i)) f)
  refine ⟨e, ?_⟩
  ext (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩)
  · change blockDiagonal' R ⟨i.val, a⟩ ⟨j.val, b⟩ =
      blockDiagonal' (fun x : {x // p x} ↦ R x.val) ⟨i, a⟩ ⟨j, b⟩
    rcases eq_or_ne i j with rfl | h
    · simp
    · rw [blockDiagonal'_apply_ne _ _ _ (Subtype.val_injective.ne h),
        blockDiagonal'_apply_ne _ _ _ h]
  · exact blockDiagonal'_apply_ne R a b (fun h ↦ j.property (h ▸ i.property))
  · exact blockDiagonal'_apply_ne R a b (fun h ↦ i.property (h.symm ▸ j.property))
  · change blockDiagonal' R ⟨i.val, a⟩ ⟨j.val, b⟩ =
      blockDiagonal' (fun x : {x // ¬p x} ↦ R x.val) ⟨i, a⟩ ⟨j, b⟩
    rcases eq_or_ne i j with rfl | h
    · simp
    · rw [blockDiagonal'_apply_ne _ _ _ (Subtype.val_injective.ne h),
        blockDiagonal'_apply_ne _ _ _ h]

-- Express a family of equal-size blocks with ordinary product indices.
private lemma uniformBlocks {ι : Type*} [DecidableEq ι] {d : ι → ℕ} {a : ℕ}
    (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ) (S : ι → Matrix (Fin a) (Fin a) ℝ)
    (hd : ∀ i, d i = a)
    (h : ∀ i p q, R i (p.cast (hd i).symm) (q.cast (hd i).symm) = S i p q) :
    Relabel (blockDiagonal' R) (blockDiagonal S) := by
  let e := (Equiv.prodComm (Fin a) ι).trans
    ((Equiv.sigmaEquivProdOfEquiv fun i ↦ finCongr (hd i)).symm)
  refine ⟨e, ?_⟩
  ext ⟨p, i⟩ ⟨q, j⟩
  change blockDiagonal' R ⟨i, p.cast (hd i).symm⟩ ⟨j, q.cast (hd j).symm⟩ =
    blockDiagonal S (p, i) (q, j)
  rcases eq_or_ne i j with rfl | hij
  · simpa only [blockDiagonal'_apply_eq, blockDiagonal_apply_eq] using h i p q
  · rw [blockDiagonal'_apply_ne _ _ _ hij, blockDiagonal_apply_ne _ _ _ hij]

private lemma rotEntry {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} {θ : ℝ}
    (hR : IsRotationBlockMatrix θ R) (hd : d = 2) (p q : Fin 2) :
    R (p.cast hd.symm) (q.cast hd.symm) = planarRotation θ p q := by
  subst d
  rw [hR]
  fin_cases p <;> fin_cases q <;> simp [planarRotation]

private lemma lineBlocks {ι : Type*} [DecidableEq ι] {d : ι → ℕ} {θ : ι → ℝ}
    (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ) (hR : ∀ i, IsRotationBlockMatrix (θ i) (R i))
    (hd : ∀ i, d i = 1) {c : ℝ} (hc : ∀ i, Real.cos (θ i) = c) :
    Relabel (blockDiagonal' R) (diagonal (fun _ : ι ↦ c)) := by
  apply (uniformBlocks R (fun _ ↦ diagonal (fun _ : Fin 1 ↦ c)) hd ?_).trans
  · refine ⟨(Equiv.uniqueProd ι (Fin 1)).symm, ?_⟩
    ext i j
    change blockDiagonal (fun _ : ι ↦ diagonal (fun _ : Fin 1 ↦ c)) (0, i) (0, j) =
      diagonal (fun _ : ι ↦ c) i j
    simp [blockDiagonal_apply, diagonal_apply]
  · intro i p q
    have he := Subsingleton.elim p q
    subst q
    rw [hR i]
    simp [hc]

private noncomputable abbrev form {ρ : Type*} (ι ν : Type*)
    [DecidableEq ρ] [DecidableEq ι] [DecidableEq ν] (θ : ρ → ℝ) :=
  blocks (blockDiagonal (fun i ↦ planarRotation (θ i)))
    (blocks (1 : Matrix ι ι ℝ) (-1 : Matrix ν ν ℝ))

private lemma renameForm {ρ ι ν ρ' ι' ν' : Type*}
    [DecidableEq ρ] [DecidableEq ι] [DecidableEq ν]
    [DecidableEq ρ'] [DecidableEq ι'] [DecidableEq ν']
    (a : ρ' ≃ ρ) (b : ι' ≃ ι) (c : ν' ≃ ν) (θ : ρ → ℝ) :
    Relabel (form ι ν θ) (form ι' ν' (θ ∘ a)) := by
  apply Relabel.blocks _ (Relabel.blocks _ _)
  · refine ⟨(Equiv.refl (Fin 2)).prodCongr a, ?_⟩
    ext ⟨p, i⟩ ⟨q, j⟩
    simp [submatrix_apply, blockDiagonal_apply]
  · exact ⟨b, submatrix_one_equiv b⟩
  · exact ⟨c, congrArg Neg.neg (submatrix_one_equiv (α := ℝ) c)⟩

-- Group all planes, positive eigenlines and negative eigenlines, before pairing any lines.
private lemma groupBlocks {κ : Type*} [Finite κ] [DecidableEq κ] (d : κ → ℕ) (θ : κ → ℝ)
    (R : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (hd : ∀ i, (d i = 1 ∧ (θ i = 0 ∨ θ i = Real.pi)) ∨ d i = 2)
    (hR : ∀ i, IsRotationBlockMatrix (θ i) (R i)) :
    ∃ (k r m : ℕ) (φ : Fin k → ℝ), Relabel (blockDiagonal' R) (form (Fin r) (Fin m) φ) := by
  classical
  let _ := Fintype.ofFinite κ
  let P := {i : κ // d i = 2}
  let L := {i : κ // ¬d i = 2}
  let F := {i : L // θ i.val = 0}
  let N := {i : L // θ i.val ≠ 0}
  have hL (i : L) := (hd i.val).resolve_right i.property
  have hplanes := uniformBlocks (fun i : P ↦ R i.val) (fun i ↦ planarRotation (θ i.val))
    (fun i ↦ i.property) (fun i ↦ rotEntry (hR i.val) i.property)
  have hplus := lineBlocks (fun i : F ↦ R i.val.val) (fun i ↦ hR i.val.val)
    (fun i ↦ (hL i.val).1) (c := 1) (fun i ↦ by rw [i.property, Real.cos_zero])
  have hminus := lineBlocks (fun i : N ↦ R i.val.val) (fun i ↦ hR i.val.val)
    (fun i ↦ (hL i.val).1) (c := -1)
    (fun i ↦ by rw [(hL i.val).2.resolve_left i.property, Real.cos_pi])
  have hn : diagonal (fun _ : N ↦ (-1 : ℝ)) = -1 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hn] at hminus
  have grouped : Relabel (blockDiagonal' R) (form F N (fun i : P ↦ θ i.val)) :=
    (splitBlocks R (fun i ↦ d i = 2)).trans (hplanes.blocks <|
      (splitBlocks (fun i : L ↦ R i.val) (fun i ↦ θ i.val = 0)).trans (hplus.blocks hminus))
  exact ⟨_, _, _, _, grouped.trans (renameForm (Fintype.equivFin P).symm (Fintype.equivFin F).symm
    (Fintype.equivFin N).symm _)⟩

private lemma relabelSelf {ι : Type*} (A : Matrix ι ι ℝ) : Relabel A A := ⟨Equiv.refl _, rfl⟩

private lemma pairNegative (m : ℕ) :
    Relabel (-1 : Matrix (Fin m) (Fin m) ℝ)
      (blocks (blockDiagonal (fun _ : Fin (m / 2) ↦ planarRotation Real.pi))
        (-1 : Matrix (Fin (m % 2)) (Fin (m % 2)) ℝ)) := by
  let e : (Fin 2 × Fin (m / 2)) ⊕ Fin (m % 2) ≃ Fin m :=
    (finProdFinEquiv.sumCongr (Equiv.refl _)).trans (finSumFinEquiv.trans (finCongr (by omega)))
  refine ⟨e, ?_⟩
  have hpi : planarRotation Real.pi = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planarRotation]
  rw [show (-1 : Matrix (Fin m) (Fin m) ℝ).submatrix e e = -1 from
    congrArg Neg.neg (submatrix_one_equiv (α := ℝ) e), hpi]
  ext (⟨p, i⟩ | i) (⟨q, j⟩ | j) <;> simp [blocks, blockDiagonal_apply, Matrix.one_apply]
  split_ifs <;> grind

-- Move the newly formed rotation planes alongside the original ones.
private def collectPlanes (α β ι ν : Type*) :
    ((Fin 2 × (α ⊕ β)) ⊕ (ι ⊕ ν)) ≃ ((Fin 2 × α) ⊕ (ι ⊕ ((Fin 2 × β) ⊕ ν))) where
  toFun
    | .inl (p, .inl a) => .inl (p, a)
    | .inl (p, .inr b) => .inr (.inr (.inl (p, b)))
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr j) => .inr (.inr (.inr j))
  invFun
    | .inl (p, a) => .inl (p, .inl a)
    | .inr (.inl i) => .inr (.inl i)
    | .inr (.inr (.inl (p, b))) => .inl (p, .inr b)
    | .inr (.inr (.inr j)) => .inr (.inr j)
  left_inv := by rintro (⟨p, a | b⟩ | i | j) <;> rfl
  right_inv := by rintro (⟨p, a⟩ | i | ⟨p, b⟩ | j) <;> rfl

private lemma pairPlanes (k r m : ℕ) (θ : Fin k → ℝ) :
    ∃ (s : ℕ) (φ : Fin s → ℝ), Relabel (form (Fin r) (Fin m) θ)
      (form (Fin r) (Fin (m % 2)) φ) := by
  let ψ : Fin k ⊕ Fin (m / 2) → ℝ := Sum.elim θ fun _ ↦ Real.pi
  let e : Fin (k + m / 2) ≃ Fin k ⊕ Fin (m / 2) := finSumFinEquiv.symm
  refine ⟨_, ψ ∘ e, ?_⟩
  apply ((relabelSelf _).blocks ((relabelSelf _).blocks (pairNegative m))).trans
  apply Relabel.trans _ (renameForm e (Equiv.refl (Fin r)) (Equiv.refl (Fin (m % 2))) ψ)
  refine ⟨collectPlanes _ _ _ _, ?_⟩
  ext (⟨p, a | b⟩ | i | j) (⟨q, a' | b'⟩ | i' | j') <;>
    simp [collectPlanes, blocks, form, ψ, submatrix_apply, blockDiagonal_apply]

private lemma det_form (k r s : ℕ) (φ : Fin k → ℝ) :
    (form (Fin r) (Fin s) φ).det = (-1 : ℝ) ^ s := by
  have hr (i : Fin k) : (planarRotation (φ i)).det = 1 :=
    (MetaMathlibExt.Matrix.planarRotation_identities 0 0 _).2.2.2.2.1
  simp [form, blocks, det_fromBlocks_zero₂₁, det_blockDiagonal, det_neg, hr]

/-- **Orthogonal block form by determinant sign.** Let $U$ be a real orthogonal $n\times n$
matrix, and let $s$ be $0$ or $1$ with $\det U=(-1)^s$. In some orthonormal basis, grouped by
blocks, $U$ has $k$ planar rotation blocks, an identity block of size $r$, and a negative
identity block of size $s$, with $2k+r+s=n$. Thus no negative scalar block remains for
determinant $+1$, and exactly one remains for determinant $-1$.

Source: S. Treil, *Linear Algebra Done Wrong* (2017), Ch. 6, Theorem 5.1, pp. 187–190
(https://www.math.brown.edu/streil/papers/LADW/LADW_2017-09-04.pdf), proves the determinant $+1$
case. Theorem 5.2, p. 190, states the determinant $-1$ case; its proof is posed as an exercise in
§5, p. 191. The empty matrix case is derived here. -/
theorem exists_rotation_blocks_of_det_sign {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ orthogonalGroup (Fin n) ℝ) (s : Fin 2) (hs : U.det = (-1 : ℝ) ^ s.val) :
    ∃ (P : Matrix (Fin n) (Fin n) ℝ), P ∈ orthogonalGroup (Fin n) ℝ ∧
      ∃ (k r : ℕ) (φ : Fin k → ℝ) (e : (Fin 2 × Fin k) ⊕ (Fin r ⊕ Fin s.val) ≃ Fin n),
        (Pᵀ * U * P).submatrix e e =
          fromBlocks (blockDiagonal fun i ↦ planarRotation (φ i)) 0 0
            (fromBlocks (1 : Matrix (Fin r) (Fin r) ℝ) 0 0
              (-1 : Matrix (Fin s.val) (Fin s.val) ℝ)) := by
  obtain ⟨P, hP, k, d, θ, hsum, R, _, hcases, hR, h⟩ :=
    U.exists_mem_orthogonalGroup_transpose_mul_mul_eq_reindex_blockDiagonal' hU
  have hbase : Relabel (Pᵀ * U * P) (blockDiagonal' R) := by
    refine ⟨finSigmaFinEquiv.trans (finCongr hsum), ?_⟩
    rw [h]
    ext i j
    simp [reindex_apply, submatrix_apply]
  obtain ⟨a, r, m, φ, hg⟩ := groupBlocks d θ R
    (fun i ↦ ((hcases i).2.2).imp_right And.left) hR
  obtain ⟨b, ψ, hp⟩ := pairPlanes a r m φ
  obtain ⟨e, hfinal⟩ := (hbase.trans hg).trans hp
  have hdetP : P.det * P.det = 1 := by
    simpa using congrArg det ((mem_orthogonalGroup_iff' _ _).mp hP)
  have hdet : (-1 : ℝ) ^ (m % 2) = (-1 : ℝ) ^ s.val := by
    rw [← det_form b r (m % 2) ψ, ← hfinal, det_submatrix_equiv_self, det_mul, det_mul,
      det_transpose, mul_right_comm, hdetP, one_mul, hs]
  have heq : m % 2 = s.val := by
    have hlt := Nat.mod_lt m (by decide : 0 < 2)
    interval_cases v : m % 2 <;> fin_cases s <;> first | rfl | norm_num [v] at hdet
  refine ⟨P, hP, b, r, ψ, ?_⟩
  change Relabel (Pᵀ * U * P) (form (Fin r) (Fin s.val) ψ)
  rw [← heq]
  exact ⟨e, hfinal⟩

end Matrix
