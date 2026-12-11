/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EquiangularLines.Multiplicity
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Real

/-!
# The upper bound for graphs with a positive semidefinite Gram form

Let $\mu > 0$ and let $G$ be a graph of maximum degree at most $\Delta$ whose matrix
$\mu I - A_G + J/2$ is positive semidefinite of rank at most $d$. Either $|V(G)|$ exceeds
$d + 1$ by at most $\varepsilon |V(G)|$ plus a constant, or the largest adjacency eigenvalue of
$G$ is at most $\mu$, some graph has spectral radius exactly $\mu$, and
$|V(G)|(k - 1) \le k(d - 1)$ for every lower bound $k$ on the number of vertices of such graphs.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, proof of Theorem 1.2 in Section 3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix Module

section Aux

variable {V : Type*} [Fintype V]

/-- The sum of the coordinates, as a linear functional. -/
private noncomputable def sumL : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ v, x v
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

private lemma mem_ker_sumL {x : V → ℝ} : x ∈ LinearMap.ker (sumL (V := V)) ↔ ∑ v, x v = 0 :=
  Iff.rfl

private lemma finrank_le_finrank_inf_add_one (W : Submodule ℝ (V → ℝ)) :
    finrank ℝ W ≤ finrank ℝ ↥(W ⊓ LinearMap.ker (sumL (V := V))) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq W (LinearMap.ker (sumL (V := V)))
  have h2 := LinearMap.finrank_range_add_finrank_ker (sumL (V := V))
  have h3 : finrank ℝ (LinearMap.range (sumL (V := V))) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (sumL (V := V)))
  have h4 := Submodule.finrank_le (W ⊔ LinearMap.ker (sumL (V := V)))
  omega

private lemma dot_self_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun v _ => mul_self_nonneg (x v)

private lemma dot_self_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun v _ => mul_self_nonneg (x v))
    ⟨v, Finset.mem_univ _, mul_self_pos.mpr (by simpa using hv)⟩

private lemma dot_abs (x : V → ℝ) :
    (fun v => |x v|) ⬝ᵥ (fun v => |x v|) = x ⬝ᵥ x := by
  simp [dotProduct, abs_mul_abs_self]

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The kernel of `μ I - A_G`. -/
private noncomputable abbrev kerB (μ : ℝ) : Submodule ℝ (V → ℝ) :=
  LinearMap.ker (toLin' (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))

private lemma mem_kerB (μ : ℝ) (x : V → ℝ) :
    x ∈ kerB G μ ↔ (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x = 0 := by
  rw [LinearMap.mem_ker, toLin'_apply]

private lemma mulVec_B (μ : ℝ) (x : V → ℝ) :
    (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x = μ • x - G.adjMatrix ℝ *ᵥ x := by
  rw [sub_mulVec, smul_mulVec, one_mulVec]

private lemma dot_B (μ : ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x) = μ * (x ⬝ᵥ x) - adjQuad G x := by
  rw [mulVec_B, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rfl

private lemma gramForm_mulVec (μ : ℝ) (x : V → ℝ) :
    gramForm G μ *ᵥ x =
      (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) *ᵥ x + fun _ => 1 / 2 * ∑ v, x v := by
  rw [gramForm, add_mulVec]
  congr 1
  ext i
  simp [mulVec, dotProduct, Finset.mul_sum]

private lemma dot_gramForm (μ : ℝ) (x : V → ℝ) :
    x ⬝ᵥ (gramForm G μ *ᵥ x) = μ * (x ⬝ᵥ x) - adjQuad G x + 1 / 2 * (∑ v, x v) ^ 2 := by
  rw [gramForm_mulVec, dotProduct_add, dot_B]
  simp only [dotProduct, ← Finset.sum_mul]
  ring

/-- `S` is closed under adjacency. -/
private def AdjClosed (S : Finset V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ S → v ∈ S

/-- Restriction of a vector to `S` (extension by zero outside `S`). -/
private def restr (S : Finset V) (x : V → ℝ) : V → ℝ :=
  fun v => if v ∈ S then x v else 0

private lemma adj_mulVec_restr {S : Finset V} (hS : AdjClosed G S) (x : V → ℝ) :
    G.adjMatrix ℝ *ᵥ restr S x = restr S (G.adjMatrix ℝ *ᵥ x) := by
  funext w
  simp only [restr, mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
  split_ifs with hw
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hadj : G.Adj w u
    · simp [hadj, hS w u hadj hw]
    · simp [hadj]
  · refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hadj : G.Adj w u
    · have hu : u ∉ S := fun hu => hw (hS u w hadj.symm hu)
      simp [hu]
    · simp [hadj]

private lemma restr_mem_kerB {μ : ℝ} {S : Finset V} (hS : AdjClosed G S) {x : V → ℝ}
    (hx : x ∈ kerB G μ) : restr S x ∈ kerB G μ := by
  rw [mem_kerB] at hx ⊢
  rw [mulVec_B] at hx ⊢
  rw [adj_mulVec_restr G hS]
  funext w
  have := congrFun hx w
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  simp only [restr]
  split_ifs
  · exact this
  · simp

omit [DecidableEq V] in
private lemma dot_adj_eq_zero {x y : V → ℝ} (h : ∀ u w, G.Adj u w → x u ≠ 0 → y w = 0) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = 0 := by
  simp only [dotProduct, mulVec, SimpleGraph.adjMatrix_apply]
  refine Finset.sum_eq_zero fun u _ => ?_
  by_cases hx : x u = 0
  · simp [hx]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun w _ => ?_)
  by_cases hadj : G.Adj u w
  · simp [h u w hadj hx]
  · simp [hadj]

omit [DecidableEq V] in
/-- The core contradiction of the case `λ₁ > μ`: two vectors supported on complementary
adjacency-closed sets, one with Rayleigh quotient above `μ` and one (nonzero) at least `μ`,
combine into a vector with coordinate sum zero violating positive semidefiniteness. -/
private lemma key_false {μ : ℝ}
    (hM : ∀ z : V → ℝ, ∑ v, z v = 0 → adjQuad G z ≤ μ * (z ⬝ᵥ z))
    (S : Finset V) (hS : AdjClosed G S) (x y : V → ℝ) (hx : ∀ v ∉ S, x v = 0)
    (hy : ∀ v ∈ S, y v = 0) (hxq : μ * (x ⬝ᵥ x) < adjQuad G x)
    (hyq : μ * (y ⬝ᵥ y) ≤ adjQuad G y) (hy0 : y ≠ 0) : False := by
  set x' : V → ℝ := fun v => |x v|
  set y' : V → ℝ := fun v => |y v|
  have hx'q : μ * (x' ⬝ᵥ x') < adjQuad G x' := by
    rw [dot_abs]; linarith [abs_adjQuad_le G x, le_abs_self (adjQuad G x)]
  have hy'q : μ * (y' ⬝ᵥ y') ≤ adjQuad G y' := by
    rw [dot_abs]; linarith [abs_adjQuad_le G y, le_abs_self (adjQuad G y)]
  have hb : 0 < ∑ v, y' v := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun v _ => abs_nonneg (y v))
      ⟨v, Finset.mem_univ _, abs_pos.mpr (by simpa using hv)⟩
  have c1 : x' ⬝ᵥ (G.adjMatrix ℝ *ᵥ y') = 0 := by
    refine dot_adj_eq_zero G fun u w huw hu => ?_
    have hu' : u ∈ S := by
      by_contra h
      exact hu (by simp [x', hx u h])
    simp [y', hy w (hS u w huw hu')]
  have c2 : y' ⬝ᵥ (G.adjMatrix ℝ *ᵥ x') = 0 := by
    refine dot_adj_eq_zero G fun u w huw hu => ?_
    have hu' : u ∉ S := fun h => hu (by simp [y', hy u h])
    have hw : w ∉ S := fun h => hu' (hS w u huw.symm h)
    simp [x', hx w hw]
  have c3 : x' ⬝ᵥ y' = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u ∈ S
    · simp [y', hy u hu]
    · simp [x', hx u hu]
  set a := ∑ v, y' v
  set b := ∑ v, x' v
  have hz : ∑ v, (a • x' - b • y') v = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    ring
  have hq := hM _ hz
  simp only [adjQuad, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, c1, c2, c3, dotProduct_comm y' x'] at hq
  simp only [adjQuad] at hx'q hy'q
  nlinarith [mul_pos (pow_pos hb 2) (sub_pos.2 hx'q), mul_nonneg (sq_nonneg b) (sub_nonneg.2 hy'q)]

omit [DecidableEq V] in
/-- Under positive semidefiniteness of the Gram form, subspaces on which the adjacency form
exceeds `μ` have dimension at most one. -/
private lemma finrank_le_one_of_pos {μ : ℝ}
    (hM : ∀ z : V → ℝ, ∑ v, z v = 0 → adjQuad G z ≤ μ * (z ⬝ᵥ z)) (W : Submodule ℝ (V → ℝ))
    (hW : ∀ x ∈ W, x ≠ 0 → μ * (x ⬝ᵥ x) < adjQuad G x) : finrank ℝ W ≤ 1 := by
  have h := finrank_le_finrank_inf_add_one W
  have hbot : W ⊓ LinearMap.ker (sumL (V := V)) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    by_contra hz0
    have h1 := hW z (Submodule.mem_inf.mp hz).1 hz0
    have h2 := hM z (mem_ker_sumL.mp (Submodule.mem_inf.mp hz).2)
    linarith
  rw [hbot, finrank_bot] at h
  omega

/-- `μ I - A_G` is positive semidefinite when the adjacency form is bounded by `μ`. -/
private lemma posSemidef_B {μ : ℝ} (hq : ∀ y : V → ℝ, adjQuad G y ≤ μ * (y ⬝ᵥ y)) :
    (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_sub, transpose_smul,
      transpose_one, (G.isSymm_adjMatrix).eq]
  · rw [star_trivial, dot_B]
    linarith [hq y]

private lemma abs_mem_kerB {μ : ℝ} (hq : ∀ y : V → ℝ, adjQuad G y ≤ μ * (y ⬝ᵥ y))
    {x : V → ℝ} (hx : x ∈ kerB G μ) : (fun v => |x v|) ∈ kerB G μ := by
  rw [mem_kerB] at hx ⊢
  have h0 := dot_B G μ x
  rw [hx, dotProduct_zero] at h0
  apply (posSemidef_B G hq).dotProduct_mulVec_zero_iff.mp
  have h1 := hq (fun v => |x v|)
  rw [dot_abs] at h1
  rw [star_trivial, dot_B, dot_abs]
  linarith [abs_adjQuad_le G x, le_abs_self (adjQuad G x)]

/-- The support of a vector. -/
private noncomputable def supp (x : V → ℝ) : Finset V :=
  Finset.univ.filter fun v => x v ≠ 0

omit [DecidableEq V] in
private lemma mem_supp {x : V → ℝ} {v : V} : v ∈ supp x ↔ x v ≠ 0 := by
  simp [supp]

/-- A nonzero vector in the kernel yields a graph with spectral radius `μ` on as many vertices
as the support of the vector. -/
private lemma exists_graph {μ : ℝ} (htop : topEig G Set.univ ≤ μ) {x : V → ℝ}
    (hxK : x ∈ kerB G μ) (hx0 : x ≠ 0) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
      spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ ∧ m = (supp x).card := by
  classical
  set S := supp x
  have hxS : SupportedOn (S : Set V) x := fun v hv => by
    by_contra h
    exact hv (mem_supp.mpr h)
  have h0 := dot_B G μ x
  rw [(mem_kerB G μ x).mp hxK, dotProduct_zero] at h0
  have hle := adjQuad_le_topEig G hxS
  have h1 : topEig G S = μ := le_antisymm ((topEig_mono G (Set.subset_univ _)).trans htop)
    (le_of_mul_le_mul_right (by linarith) (dot_self_pos hx0))
  have h2 : spectralRadius ℝ ((G.induce (S : Set V)).adjMatrix ℝ) = ENNReal.ofReal μ := by
    rw [spectralRadius_adjMatrix, topEig_induce, h1]
  let e := (Fintype.equivFin (S : Set V)).symm
  refine ⟨_, (G.induce (S : Set V)).comap e, inferInstance, ?_, by simp⟩
  have h3 : ((G.induce (S : Set V)).comap e).adjMatrix ℝ =
      reindexAlgEquiv ℝ ℝ e.symm ((G.induce (S : Set V)).adjMatrix ℝ) := by
    ext i j
    simp only [coe_reindexAlgEquiv, reindex_apply, submatrix_apply, Equiv.symm_symm,
      SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj]
  rw [h3]
  unfold spectralRadius at h2 ⊢
  rw [quasispectrum_eq_spectrum_union_zero, AlgEquiv.spectrum_eq,
    ← quasispectrum_eq_spectrum_union_zero]
  exact h2

/-- The subspace of vectors supported on `T`. -/
private def supSub (T : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {x | ∀ v ∉ T, x v = 0}
  add_mem' hx hy v hv := by simp [hx v hv, hy v hv]
  zero_mem' _ _ := rfl
  smul_mem' c x hx v hv := by simp [hx v hv]

omit [Fintype V] [DecidableEq V] in
private lemma mem_supSub {T : Finset V} {x : V → ℝ} : x ∈ supSub T ↔ ∀ v ∉ T, x v = 0 :=
  Iff.rfl

/-- Closed-set induction: if every nonnegative nonzero kernel vector has support of size at
least `k`, then `k · dim (K ∩ {supported on T}) ≤ |T|` for every adjacency-closed `T`. -/
private lemma count_aux {μ : ℝ} (hμ : 0 < μ) (k : ℕ)
    (habs : ∀ x ∈ kerB G μ, (fun v => |x v|) ∈ kerB G μ)
    (hsupp : ∀ x ∈ kerB G μ, x ≠ 0 → (∀ v, 0 ≤ x v) → k ≤ (supp x).card) :
    ∀ n (T : Finset V), T.card = n → AdjClosed G T →
      k * finrank ℝ ↥(kerB G μ ⊓ supSub T) ≤ T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hTn hT
  by_cases hbot : kerB G μ ⊓ supSub T = ⊥
  · rw [hbot, finrank_bot]
    simp
  obtain ⟨x0, hx0, hx00⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  classical
  have hex : ∃ m, ∃ x ∈ kerB G μ ⊓ supSub T, x ≠ 0 ∧ (supp x).card = m :=
    ⟨_, x0, hx0, hx00, rfl⟩
  obtain ⟨x, hxKT, hx0, hxm⟩ := Nat.find_spec hex
  have hmin : ∀ y ∈ kerB G μ ⊓ supSub T, y ≠ 0 → (supp x).card ≤ (supp y).card :=
    fun y hy hy0 => hxm ▸ Nat.find_min' hex ⟨y, hy, hy0, rfl⟩
  set S := supp x with hSdef
  have hxK := (Submodule.mem_inf.mp hxKT).1
  have hxT := mem_supSub.mp (Submodule.mem_inf.mp hxKT).2
  have hST : S ⊆ T := fun v hv => by
    by_contra h
    exact mem_supp.mp hv (hxT v h)
  have hxS : ∀ v ∉ S, x v = 0 := fun v hv => by
    by_contra h
    exact hv (mem_supp.mpr h)
  obtain ⟨v0, hv0⟩ : S.Nonempty := by
    obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
    exact ⟨v, mem_supp.mpr (by simpa using hv)⟩
  have habsx := habs x hxK
  have hsuppabs : supp (fun v => |x v|) = S := by
    ext v
    simp [mem_supp, S]
  have hkS : k ≤ S.card := by
    rw [← hsuppabs]
    refine hsupp _ habsx (fun h => hx0 ?_) (fun v => abs_nonneg _)
    funext v
    simpa using congrFun h v
  -- `S` is adjacency-closed
  have hScl : AdjClosed G S := by
    intro u w huw hu
    have hy := congrFun ((mem_kerB G μ _).mp habsx) w
    rw [mulVec_B] at hy
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hy
    have hsum : (G.adjMatrix ℝ *ᵥ fun v => |x v|) w =
        ∑ v, G.adjMatrix ℝ w v * |x v| := rfl
    have hsingle : G.adjMatrix ℝ w u * |x u| ≤ ∑ v, G.adjMatrix ℝ w v * |x v| :=
      Finset.single_le_sum (f := fun v => G.adjMatrix ℝ w v * |x v|)
        (fun v _ => mul_nonneg (by simp [SimpleGraph.adjMatrix_apply]; split_ifs <;> simp)
          (abs_nonneg _)) (Finset.mem_univ u)
    have hwu : G.adjMatrix ℝ w u = 1 := by simp [SimpleGraph.adjMatrix_apply, huw.symm]
    have hxu : 0 < |x u| := abs_pos.mpr (mem_supp.mp hu)
    rw [hwu, one_mul] at hsingle
    have hxw : 0 < |x w| := by
      by_contra h
      push Not at h
      nlinarith [abs_nonneg (x w)]
    exact mem_supp.mpr (abs_pos.mp hxw)
  -- the kernel vectors supported on `S` are multiples of `x`
  have hdim1 : finrank ℝ ↥(kerB G μ ⊓ supSub S) ≤ 1 := by
    have hle : kerB G μ ⊓ supSub S ≤ ℝ ∙ x := by
      intro y hy
      have hyK := (Submodule.mem_inf.mp hy).1
      have hyS := mem_supSub.mp (Submodule.mem_inf.mp hy).2
      set c := y v0 / x v0
      have hz : y - c • x = 0 := by
        by_contra hz0
        have hzKT : y - c • x ∈ kerB G μ ⊓ supSub T := by
          refine Submodule.mem_inf.mpr ⟨sub_mem hyK (Submodule.smul_mem _ _ hxK), ?_⟩
          intro v hv
          have hvS : v ∉ S := fun h => hv (hST h)
          simp [hyS v hvS, hxS v hvS]
        have hsub : supp (y - c • x) ⊆ S.erase v0 := by
          intro v hv
          have hv' := mem_supp.mp hv
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · rintro rfl
            apply hv'
            simp [c, div_mul_cancel₀ _ (mem_supp.mp hv0)]
          · by_contra hvS
            exact hv' (by simp [hyS v hvS, hxS v hvS])
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hv0] at this
        have := hmin _ hzKT hz0
        have : 0 < S.card := Finset.card_pos.mpr ⟨v0, hv0⟩
        omega
      exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hz).symm⟩
    calc finrank ℝ ↥(kerB G μ ⊓ supSub S) ≤ finrank ℝ ↥(ℝ ∙ x) := Submodule.finrank_mono hle
      _ = 1 := finrank_span_singleton hx0
  -- split along `S` and `T \ S`
  set T' := T \ S
  have hT'cl : AdjClosed G T' := by
    intro u w huw hu
    rw [Finset.mem_sdiff] at hu ⊢
    exact ⟨hT u w huw hu.1, fun hw => hu.2 (hScl w u huw.symm hw)⟩
  have hT'card : T'.card = T.card - S.card := Finset.card_sdiff_of_subset hST
  have hSle : S.card ≤ T.card := Finset.card_le_card hST
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨v0, hv0⟩
  have hsplit : kerB G μ ⊓ supSub T ≤ (kerB G μ ⊓ supSub S) ⊔ (kerB G μ ⊓ supSub T') := by
    intro y hy
    have hyK := (Submodule.mem_inf.mp hy).1
    have hyT := mem_supSub.mp (Submodule.mem_inf.mp hy).2
    refine Submodule.mem_sup.mpr ⟨restr S y, ?_, y - restr S y, ?_, by abel⟩
    · refine Submodule.mem_inf.mpr ⟨restr_mem_kerB G hScl hyK, fun v hv => ?_⟩
      simp [restr, hv]
    · refine Submodule.mem_inf.mpr ⟨sub_mem hyK (restr_mem_kerB G hScl hyK), fun v hv => ?_⟩
      rw [Finset.mem_sdiff, not_and_not_right] at hv
      by_cases hvT : v ∈ T
      · simp [restr, hv hvT]
      · have hvS : v ∉ S := fun h => hvT (hST h)
        simp [restr, hvS, hyT v hvT]
  have h1 := Submodule.finrank_mono hsplit
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (kerB G μ ⊓ supSub S)
    (kerB G μ ⊓ supSub T')
  have h3 := ih T'.card (by omega) T' rfl hT'cl
  calc k * finrank ℝ ↥(kerB G μ ⊓ supSub T)
      ≤ k * (1 + finrank ℝ ↥(kerB G μ ⊓ supSub T')) := Nat.mul_le_mul_left _ (by omega)
    _ = k + k * finrank ℝ ↥(kerB G μ ⊓ supSub T') := by ring
    _ ≤ T.card := by
      generalize k * finrank ℝ ↥(kerB G μ ⊓ supSub T') = P at h3 ⊢
      omega

end Aux

section Induce

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V)
  [DecidablePred (· ∈ s)]

/-- Extension by zero from `s` to `V`. -/
private def extZ : (s → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun y v := if h : v ∈ s then y ⟨v, h⟩ else 0
  map_add' y z := by
    ext v
    by_cases h : v ∈ s <;> simp [h]
  map_smul' a y := by
    ext v
    by_cases h : v ∈ s <;> simp [h]

omit [Fintype V] in
private lemma extZ_apply_coe (y : s → ℝ) (t : s) : extZ s y t = y t := by
  simp [extZ]

omit [Fintype V] in
private lemma extZ_apply_of_notMem (y : s → ℝ) {v : V} (hv : v ∉ s) : extZ s y v = 0 := by
  simp [extZ, hv]

omit [Fintype V] in
private lemma extZ_injective : Function.Injective (extZ s) := by
  intro y z h
  funext t
  simpa [extZ_apply_coe] using congrFun h t

variable [Fintype s]

omit [DecidablePred (· ∈ s)] in
private lemma sum_eq_sum_subtype (f : V → ℝ) (hf : ∀ v ∉ s, f v = 0) :
    ∑ v, f v = ∑ t : s, f t := by
  rw [← Finset.sum_subtype s.toFinset (by simp) f]
  exact (Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hv => hf v (by simpa using hv))).symm

variable [DecidableRel (G.induce s).Adj]

private lemma adjMatrix_mulVec_extZ (y : s → ℝ) (t : s) :
    (G.adjMatrix ℝ *ᵥ extZ s y) t = ((G.induce s).adjMatrix ℝ *ᵥ y) t := by
  simp only [mulVec, dotProduct]
  rw [sum_eq_sum_subtype s _ (fun v hv => by simp [extZ_apply_of_notMem s y hv])]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [extZ_apply_coe]
  simp [SimpleGraph.adjMatrix_apply]

private lemma adjQuad_extZ (y : s → ℝ) : adjQuad G (extZ s y) = adjQuad (G.induce s) y := by
  unfold adjQuad
  simp only [dotProduct]
  rw [sum_eq_sum_subtype s _ (fun v hv => by simp [extZ_apply_of_notMem s y hv])]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [extZ_apply_coe, adjMatrix_mulVec_extZ]

omit [DecidableRel G.Adj] [DecidableRel (G.induce s).Adj] in
private lemma dot_extZ (y : s → ℝ) : extZ s y ⬝ᵥ extZ s y = y ⬝ᵥ y := by
  simp only [dotProduct]
  rw [sum_eq_sum_subtype s _ (fun v hv => by simp [extZ_apply_of_notMem s y hv])]
  simp [extZ_apply_coe]

omit [DecidablePred (· ∈ s)] in
private lemma degree_induce_le (t : s) : (G.induce s).degree t ≤ G.degree t := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val (fun u hu => ?_)
    (fun a _ b _ h => Subtype.ext h)
  simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hu ⊢
  exact hu

end Induce

section CaseB

/-- **The case `λ₁(G) > μ`.** The kernel of `μ I - A_G` has dimension at most `ε |V| + n₀`. -/
private lemma finrank_kerB_le_of_lt {μ : ℝ} {Δ : ℕ} {ε : ℝ} (hε : 0 < ε) {n₀ : ℕ}
    (hn₀ : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → (∀ v, G.degree v ≤ Δ) →
      (∀ W : Submodule ℝ (V → ℝ),
        (∀ x ∈ W, x ≠ 0 → μ * (x ⬝ᵥ x) < adjQuad G x) → Module.finrank ℝ W ≤ 1) →
      n₀ ≤ Fintype.card V →
      (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ))) :
        ℝ) ≤ ε * Fintype.card V)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ Δ)
    (hM : ∀ z : V → ℝ, ∑ v, z v = 0 → adjQuad G z ≤ μ * (z ⬝ᵥ z))
    (htop : μ < topEig G Set.univ) :
    (finrank ℝ (kerB G μ) : ℝ) ≤ ε * Fintype.card V + n₀ := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have h := Submodule.finrank_le (kerB G μ)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_zero] at h
    have h0 : finrank ℝ (kerB G μ) = 0 := by omega
    rw [h0, Fintype.card_eq_zero]
    simp
  obtain ⟨x0, -, -, hx0n, hx0q⟩ := exists_nonneg_eq_topEig G (S := Set.univ) Set.univ_nonempty
  have hsu : SupportedOn Set.univ x0 := fun v hv => absurd (Set.mem_univ v) hv
  have heig := mulVec_eq_topEig_smul G hsu (by rw [hx0q, hx0n, mul_one])
  have hx00 : x0 ≠ 0 := by
    rintro rfl
    simp at hx0n
  obtain ⟨v0, hv0⟩ := Function.ne_iff.mp hx00
  set c := G.connectedComponentMk v0
  set Cf : Finset V := Finset.univ.filter fun v => G.connectedComponentMk v = c
  have hCcl : AdjClosed G Cf := fun u v huv hu => by
    simp only [Cf, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [← SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv, hu]
  set x1 := restr Cf x0
  have hAx1 : G.adjMatrix ℝ *ᵥ x1 = topEig G Set.univ • x1 := by
    rw [adj_mulVec_restr G hCcl]
    funext v
    simp only [x1, restr, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact heig v (Set.mem_univ v)
    · simp
  have hv0C : v0 ∈ Cf := by simp [Cf, c]
  have hx1pos : 0 < x1 ⬝ᵥ x1 := dot_self_pos fun h => hv0 (by
    have := congrFun h v0
    simp only [x1, restr, hv0C, ↓reduceIte] at this
    simpa using this)
  have hx1q : μ * (x1 ⬝ᵥ x1) < adjQuad G x1 := by
    rw [adjQuad, hAx1, dotProduct_smul, smul_eq_mul]
    exact mul_lt_mul_of_pos_right htop hx1pos
  have hKsupp : ∀ x ∈ kerB G μ, ∀ v ∉ Cf, x v = 0 := by
    intro x hx v hv
    set y := x - restr Cf x
    have hyK : y ∈ kerB G μ := sub_mem hx (restr_mem_kerB G hCcl hx)
    have hyS : ∀ w ∈ Cf, y w = 0 := fun w hw => by simp [y, restr, hw]
    by_contra hxv
    have hy0 : y ≠ 0 := fun h => hxv (by
      have := congrFun h v
      simpa [y, restr, hv] using this)
    have hyq : μ * (y ⬝ᵥ y) ≤ adjQuad G y := by
      have := dot_B G μ y
      rw [(mem_kerB G μ y).mp hyK, dotProduct_zero] at this
      linarith
    exact key_false G hM Cf hCcl x1 y (fun w hw => by simp [x1, restr, hw]) hyS hx1q hyq hy0
  -- transfer to the induced graph on the component
  set s := c.supp
  have hCs : ∀ v, v ∈ Cf ↔ v ∈ s := fun v => by
    simp [Cf, s, SimpleGraph.ConnectedComponent.mem_supp_iff]
  have hconn : (G.induce s).Connected :=
    (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp c).1
  have hdeg' : ∀ t, (G.induce s).degree t ≤ Δ := fun t =>
    (degree_induce_le G s t).trans (hdeg t)
  have hW' : ∀ W : Submodule ℝ (s → ℝ),
      (∀ y ∈ W, y ≠ 0 → μ * (y ⬝ᵥ y) < adjQuad (G.induce s) y) → finrank ℝ W ≤ 1 := by
    intro W hW
    rw [(Submodule.equivMapOfInjective _ (extZ_injective s) W).finrank_eq]
    refine finrank_le_one_of_pos G hM _ ?_
    rintro z ⟨y, hy, rfl⟩ hz0
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hz0
    rw [dot_extZ, adjQuad_extZ]
    exact hW y hy hy0
  have hRK : ∀ x ∈ kerB G μ,
      LinearMap.funLeft ℝ ℝ (Subtype.val : s → V) x ∈ kerB (G.induce s) μ := by
    intro x hx
    have hxE : extZ s (fun t => x t) = x := by
      funext v
      by_cases hv : v ∈ s
      · simp [extZ, hv]
      · simp [extZ, hv, hKsupp x hx v fun h => hv ((hCs v).1 h)]
    rw [mem_kerB] at hx ⊢
    funext t
    have := congrFun hx t
    rw [mulVec_B] at this ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      LinearMap.funLeft_apply] at this ⊢
    rw [← adjMatrix_mulVec_extZ G s]
    convert this using 3
    exact hxE
  let f : kerB G μ →ₗ[ℝ] kerB (G.induce s) μ :=
    (LinearMap.funLeft ℝ ℝ (Subtype.val : s → V)).restrict hRK
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    funext v
    by_cases hv : v ∈ s
    · have := congrArg (fun z : kerB (G.induce s) μ => (z : s → ℝ) ⟨v, hv⟩) hab
      simpa [f] using this
    · rw [hKsupp _ a.2 v fun h => hv ((hCs v).1 h), hKsupp _ b.2 v fun h => hv ((hCs v).1 h)]
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have hcard : Fintype.card s ≤ Fintype.card V := Fintype.card_subtype_le _
  have hcardR : (Fintype.card s : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have h2 : (finrank ℝ (kerB (G.induce s) μ) : ℝ) ≤ ε * Fintype.card V + n₀ := by
    by_cases hn : n₀ ≤ Fintype.card s
    · have := hn₀ s (G.induce s) hconn hdeg' hW' hn
      have : ε * Fintype.card s ≤ ε * Fintype.card V := mul_le_mul_of_nonneg_left hcardR hε.le
      have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
      linarith
    · have h3 := Submodule.finrank_le (kerB (G.induce s) μ)
      rw [Module.finrank_fintype_fun_eq_card] at h3
      have : (finrank ℝ (kerB (G.induce s) μ) : ℝ) ≤ n₀ := by exact_mod_cast (by omega)
      have : 0 ≤ ε * Fintype.card V := by positivity
      linarith
  calc (finrank ℝ (kerB G μ) : ℝ) ≤ finrank ℝ (kerB (G.induce s) μ) := by exact_mod_cast h1
    _ ≤ _ := h2

end CaseB


/-- **Upper bound from the Gram form.** Let $\mu > 0$, $\Delta \in \mathbb{N}$, $\varepsilon > 0$,
and let $k \in \mathbb{N}$ be such that every simple graph whose adjacency matrix has spectral
radius $\mu$ has at least $k$ vertices. There is $C \in \mathbb{N}$ such that every finite simple
graph $G$ of maximum degree at most $\Delta$ whose matrix $\mu I - A_G + J/2$ is positive
semidefinite of rank at most $d$ satisfies $|V| \le d + 1 + \varepsilon |V| + C$, or else
$|V|(k - 1) \le k(d - 1)$ and some simple graph has spectral radius $\mu$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), proof of Theorem 1.2 (this two-case form is derived
here from that proof). -/
theorem exists_card_le_of_gramForm {μ : ℝ} (hμ : 0 < μ) (Δ : ℕ) {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hk : ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
      spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ → k ≤ m) :
    ∃ C : ℕ, ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ Δ) → (gramForm G μ).PosSemidef →
      (gramForm G μ).rank ≤ d →
      (Fintype.card V : ℝ) ≤ d + 1 + ε * Fintype.card V + C ∨
        ((Fintype.card V : ℝ) * (k - 1) ≤ k * ((d : ℝ) - 1) ∧
          ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj),
            spectralRadius ℝ (H.adjMatrix ℝ) = ENNReal.ofReal μ) := by
  obtain ⟨n₀, hn₀⟩ := exists_finrank_ker_le Δ 1 hμ hε
  refine ⟨n₀, fun d V _ _ G _ hdeg hpsd hrank => ?_⟩
  have hN : (gramForm G μ).rank + finrank ℝ (LinearMap.ker (toLin' (gramForm G μ))) =
      Fintype.card V := by
    rw [Matrix.rank, ← toLin'_apply', LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_fintype_fun_eq_card]
  have hMq : ∀ z : V → ℝ, 0 ≤ μ * (z ⬝ᵥ z) - adjQuad G z + 1 / 2 * (∑ v, z v) ^ 2 := by
    intro z
    have := hpsd.dotProduct_mulVec_nonneg z
    rwa [star_trivial, dot_gramForm] at this
  have hM : ∀ z : V → ℝ, ∑ v, z v = 0 → adjQuad G z ≤ μ * (z ⬝ᵥ z) := by
    intro z hz
    have := hMq z
    rw [hz] at this
    norm_num at this
    linarith
  by_cases htop : μ < topEig G Set.univ
  · -- `λ₁(G) > μ`: the multiplicity of `μ` is sublinear
    left
    have hB := finrank_kerB_le_of_lt hε hn₀ G hdeg hM htop
    have hsub : LinearMap.ker (toLin' (gramForm G μ)) ⊓ LinearMap.ker (sumL (V := V)) ≤
        kerB G μ := by
      intro x hx
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
      rw [LinearMap.mem_ker, toLin'_apply, gramForm_mulVec, mem_ker_sumL.mp h2] at h1
      have h0 : (fun _ : V => (1 / 2 : ℝ) * 0) = 0 := by
        funext
        simp
      rw [h0, add_zero] at h1
      rwa [mem_kerB]
    have h1 := finrank_le_finrank_inf_add_one (LinearMap.ker (toLin' (gramForm G μ)))
    have h2 := Submodule.finrank_mono hsub
    have h4 : (Fintype.card V : ℝ) ≤ d + finrank ℝ (kerB G μ) + 1 := by
      exact_mod_cast (by omega : Fintype.card V ≤ d + finrank ℝ (kerB G μ) + 1)
    linarith
  · -- `λ₁(G) ≤ μ`: `μ I - A_G` is positive semidefinite
    push Not at htop
    have hq : ∀ y : V → ℝ, adjQuad G y ≤ μ * (y ⬝ᵥ y) := fun y => by
      have := adjQuad_le_topEig G (S := Set.univ) (x := y)
        (fun v hv => absurd (Set.mem_univ v) hv)
      nlinarith [dot_self_nonneg y]
    have hsub : LinearMap.ker (toLin' (gramForm G μ)) ≤
        kerB G μ ⊓ LinearMap.ker (sumL (V := V)) := by
      intro x hx
      rw [LinearMap.mem_ker, toLin'_apply] at hx
      have h0 := dot_gramForm G μ x
      rw [hx, dotProduct_zero] at h0
      have h5 : (∑ v, x v) ^ 2 = 0 := by nlinarith [hq x, sq_nonneg (∑ v, x v)]
      have h6 : ∑ v, x v = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h5
      refine Submodule.mem_inf.mpr ⟨?_, mem_ker_sumL.mpr h6⟩
      rw [mem_kerB]
      refine (posSemidef_B G hq).dotProduct_mulVec_zero_iff.mp ?_
      rw [star_trivial, dot_B]
      rw [h5] at h0
      linarith
    have h2 := Submodule.finrank_mono hsub
    have h3 := Submodule.finrank_mono
      (inf_le_left : kerB G μ ⊓ LinearMap.ker (sumL (V := V)) ≤ kerB G μ)
    by_cases hK : kerB G μ = ⊥
    · left
      have hK0 : finrank ℝ (kerB G μ) = 0 := by rw [hK, finrank_bot]
      have : (Fintype.card V : ℝ) ≤ d := by exact_mod_cast (by omega : Fintype.card V ≤ d)
      have : 0 ≤ ε * (Fintype.card V : ℝ) := by positivity
      have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
      linarith
    · right
      obtain ⟨x, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
      have hyK := abs_mem_kerB G hq hxK
      have hy0 : (fun v => |x v|) ≠ 0 := fun h =>
        hx0 (funext fun v => by simpa using congrFun h v)
      obtain ⟨m, H, hH, hHsr, -⟩ := exists_graph G htop hyK hy0
      have hsy : 0 < ∑ v, |x v| := by
        obtain ⟨v, hv⟩ := Function.ne_iff.mp hx0
        exact Finset.sum_pos' (fun v _ => abs_nonneg (x v))
          ⟨v, Finset.mem_univ _, abs_pos.mpr (by simpa using hv)⟩
      have hlt : kerB G μ ⊓ LinearMap.ker (sumL (V := V)) < kerB G μ := by
        refine lt_of_le_of_ne inf_le_left fun h => ?_
        have hy : (fun v => |x v|) ∈ kerB G μ ⊓ LinearMap.ker (sumL (V := V)) := by
          rw [h]
          exact hyK
        have := mem_ker_sumL.mp (Submodule.mem_inf.mp hy).2
        linarith
      have h4 := Submodule.finrank_lt_finrank_of_lt hlt
      have hcount := count_aux G hμ k (fun x hx => abs_mem_kerB G hq hx)
        (fun x hx hx0 _ => by
          obtain ⟨m, H, hH, hHsr, hm⟩ := exists_graph G htop hx hx0
          rw [← hm]
          exact @hk m H hH hHsr) _ Finset.univ rfl (fun _ _ _ _ => Finset.mem_univ _)
      have h5 : finrank ℝ (kerB G μ) ≤ finrank ℝ ↥(kerB G μ ⊓ supSub Finset.univ) :=
        Submodule.finrank_mono (le_inf le_rfl fun x _ v hv => absurd (Finset.mem_univ v) hv)
      rw [Finset.card_univ] at hcount
      refine ⟨?_, m, H, hH, hHsr⟩
      have h6 : Fintype.card V + 1 ≤ d + finrank ℝ (kerB G μ) := by omega
      have h7 : k * finrank ℝ (kerB G μ) ≤ Fintype.card V :=
        (Nat.mul_le_mul_left k h5).trans hcount
      have h6' : (Fintype.card V : ℝ) + 1 ≤ d + finrank ℝ (kerB G μ) := by exact_mod_cast h6
      have h7' : (k : ℝ) * finrank ℝ (kerB G μ) ≤ Fintype.card V := by exact_mod_cast h7
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left h6' hk0]

end MathlibExt.Combinatorics.EquiangularLines
