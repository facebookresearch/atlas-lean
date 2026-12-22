/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-!
# Equiangular families and Gram forms of graphs

* `gramForm G μ` is the matrix $\mu I - A_G + J/2$, where $J$ is the all-ones matrix.
* `negGraph w α` is the graph on the index set of a family of vectors `w` whose edges join the
  pairs with inner product $-\alpha$.
* `posSemidef_allOnes`: the all-ones matrix $J$ is positive semidefinite.

Let $0 < \alpha < 1$ and $\mu = (1 - \alpha)/(2\alpha)$. The Gram matrix of unit vectors with
pairwise inner products $\pm\alpha$ is $2\alpha(\mu I - A_G + J/2)$, where $G$ joins the pairs
with inner product $-\alpha$; conversely a graph whose matrix $\mu I - A_G + J/2$ is positive
semidefinite of rank at most $d$ comes from such vectors in $\mathbb{R}^d$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), 729–743, Lemma 3.1.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.EquiangularLines

open Matrix

section Defs

variable {V : Type*}

/-- **Gram form of a graph.** For a finite simple graph $G$ and a real number $\mu$,
`gramForm G μ` is the matrix $\mu I - A_G + \frac12 J$, where $J$ is the all-ones matrix. -/
noncomputable def gramForm [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (μ : ℝ) :
    Matrix V V ℝ :=
  μ • (1 : Matrix V V ℝ) - G.adjMatrix ℝ + (1 / 2 : ℝ) • Matrix.of fun _ _ => 1

/-- **Graph of negative inner products.** For a family $(w_i)_{i \in \iota}$ of vectors in a real
inner product space and a real number $\alpha$, `negGraph w α` joins distinct indices $i \ne j$
exactly when $\langle w_i, w_j \rangle = -\alpha$. -/
def negGraph {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ι → E)
    (α : ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ inner ℝ (w i) (w j) = -α
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

noncomputable instance {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w : ι → E)
    (α : ℝ) : DecidableRel (negGraph w α).Adj :=
  Classical.decRel _

end Defs

/-- **The all-ones matrix is positive semidefinite.** For any type $V$, the real
$V \times V$ matrix $J$ all of whose entries are $1$ is positive semidefinite. Standard fact,
derived here. -/
theorem posSemidef_allOnes {V : Type*} :
    (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ).PosSemidef := by
  have hJ : (Matrix.of fun _ _ => (1 : ℝ) : Matrix V V ℝ) =
      vecMulVec (fun _ => (1 : ℝ)) (star fun _ => (1 : ℝ)) := by
    ext i j
    simp [vecMulVec_apply]
  rw [hJ]
  exact posSemidef_vecMulVec_self_star _

/-- Entries of `gramForm G μ`. -/
private lemma gramForm_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) (i j : V) :
    gramForm G μ i j = (if i = j then μ else 0) - (if G.Adj i j then 1 else 0) + 1 / 2 := by
  unfold gramForm
  simp [Matrix.one_apply]

/-- Entries of `2α • gramForm G μ` for `μ = (1 - α) / (2α)`: `1` on the diagonal, `-α` on edges
and `α` on non-edges. -/
private lemma smul_gramForm_apply {α : ℝ} (hα : 0 < α) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    ((2 * α) • gramForm G ((1 - α) / (2 * α))) i j =
      if i = j then 1 else if G.Adj i j then -α else α := by
  rw [Matrix.smul_apply, gramForm_apply, smul_eq_mul]
  split_ifs with h₁ h₂ h₂
  · exact absurd h₂ (h₁ ▸ G.loopless.irrefl i)
  · field_simp
    ring
  · ring
  · ring

/-- The Gram form of the negative-inner-product graph is a positive multiple of the Gram matrix
of the family. -/
private lemma gramForm_negGraph_eq_smul_gram {α : ℝ} (hα : 0 < α) {d : ℕ} {V : Type*}
    [DecidableEq V] (w : V → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) :
    gramForm (negGraph w α) ((1 - α) / (2 * α)) = (1 / (2 * α)) • gram ℝ w := by
  refine Matrix.ext fun i j => ?_
  rw [gramForm_apply, Matrix.smul_apply, gram_apply, smul_eq_mul]
  split_ifs with hij hadj hadj
  · exact absurd hadj (hij ▸ (negGraph w α).loopless.irrefl i)
  · subst hij
    rw [real_inner_self_eq_norm_sq, hw]
    field_simp
    ring
  · rw [hadj.2]
    field_simp
    ring
  · rw [((abs_eq hα.le).1 (hwα i j hij)).resolve_right fun h => hadj ⟨hij, h⟩]
    field_simp
    ring

/-- **Gram form of an equiangular family.** Let $0 < \alpha$ and let $w_i$ ($i \in V$) be unit
vectors in $\mathbb{R}^d$ with $|\langle w_i, w_j \rangle| = \alpha$ for $i \ne j$. With
$\mu = (1 - \alpha)/(2\alpha)$ and $G$ the graph of negative inner products, the matrix
$\mu I - A_G + J/2$ is positive semidefinite of rank at most $d$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Lemma 3.1. -/
theorem gramForm_negGraph {α : ℝ} (hα : 0 < α) {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → EuclideanSpace ℝ (Fin d)) (hw : ∀ i, ‖w i‖ = 1)
    (hwα : ∀ i j, i ≠ j → |inner ℝ (w i) (w j)| = α) :
    (gramForm (negGraph w α) ((1 - α) / (2 * α))).PosSemidef ∧
      (gramForm (negGraph w α) ((1 - α) / (2 * α))).rank ≤ d := by
  rw [gramForm_negGraph_eq_smul_gram hα w hw hwα]
  refine ⟨(posSemidef_gram ℝ w).smul (by positivity), ?_⟩
  rw [gram_eq_conjTranspose_mul (EuclideanSpace.basisFun (Fin d) ℝ) w, ← smul_mul]
  exact (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans (Fintype.card_fin d).le)

open scoped MatrixOrder in
/-- **Equiangular family of a graph.** Let $0 < \alpha < 1$, $\mu = (1 - \alpha)/(2\alpha)$, and
let $G$ be a finite simple graph on $V$ whose matrix $\mu I - A_G + J/2$ is positive
semidefinite of rank at most $d$. Then there is a set of $|V|$ unit vectors in $\mathbb{R}^d$
with pairwise inner products $\pm\alpha$.

Source: Z. Jiang, J. Tidor, Y. Yao, S. Zhang, and Y. Zhao, *Equiangular lines with a fixed
angle*, Ann. of Math. (2) 194 (2021), Lemma 3.1. -/
theorem exists_finset_of_gramForm {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {d : ℕ} {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpsd : (gramForm G ((1 - α) / (2 * α))).PosSemidef)
    (hrank : (gramForm G ((1 - α) / (2 * α))).rank ≤ d) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)), s.card = Fintype.card V ∧ (∀ x ∈ s, ‖x‖ = 1) ∧
      (s : Set (EuclideanSpace ℝ (Fin d))).Pairwise fun x y => |inner ℝ x y| = α := by
  obtain ⟨hα0, hα1⟩ := hα
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (hpsd.smul (by positivity : (0 : ℝ) ≤ 2 * α)).nonneg
  have hΓ : ∀ i j, (star B * B) i j = if i = j then 1 else if G.Adj i j then -α else α := by
    intro i j
    rw [← hB, smul_gramForm_apply hα0]
  have hrankB : B.rank ≤ d := by
    rw [← rank_conjTranspose_mul_self, ← star_eq_conjTranspose, ← hB, ← smul_one_mul]
    exact (rank_mul_le_right _ _).trans hrank
  let e : (V → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ V := (WithLp.linearEquiv 2 ℝ (V → ℝ)).symm
  let c : V → EuclideanSpace ℝ V := fun i => e (B.col i)
  have hc : ∀ i j, inner ℝ (c i) (c j) = (star B * B) i j := by
    intro i j
    rw [star_eq_conjTranspose, Matrix.mul_apply]
    simp [c, e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  let W := Submodule.span ℝ (Set.range c)
  have hW : Module.finrank ℝ W ≤ d := by
    have hWeq : W = (Submodule.span ℝ (Set.range B.col)).map (e : (V → ℝ) →ₗ[ℝ] _) := by
      rw [← Submodule.span_image, ← Set.range_comp]
      rfl
    rw [hWeq, LinearEquiv.finrank_map_eq, ← rank_eq_finrank_span_cols]
    exact hrankB
  let b := stdOrthonormalBasis ℝ W
  let v : Fin (Module.finrank ℝ W) → EuclideanSpace ℝ (Fin d) :=
    fun k => EuclideanSpace.single (Fin.castLE hW k) 1
  have hv : Orthonormal ℝ v :=
    EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective hW)
  let x : V → W := fun i => ⟨c i, Submodule.subset_span (Set.mem_range_self i)⟩
  let u : V → EuclideanSpace ℝ (Fin d) := fun i => ∑ k, b.repr (x i) k • v k
  have hu : ∀ i j, inner ℝ (u i) (u j) = if i = j then 1 else if G.Adj i j then -α else α := by
    intro i j
    have hx : inner ℝ (x i) (x j) = inner ℝ (c i) (c j) := rfl
    rw [← hΓ, ← hc, ← hx, ← b.repr.inner_map_map (x i) (x j), hv.inner_sum]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hnorm : ∀ i, ‖u i‖ = 1 := by
    intro i
    have h : ‖u i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hu]
      simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hoff : ∀ i j, i ≠ j → |inner ℝ (u i) (u j)| = α := by
    intro i j hij
    rw [hu]
    simp only [hij, ↓reduceIte]
    split_ifs <;> simp [abs_of_pos hα0]
  have hinj : Function.Injective u := by
    intro i j h
    by_contra hij
    have h' := hoff i j hij
    rw [h, real_inner_self_eq_norm_sq, hnorm] at h'
    norm_num at h'
    linarith
  refine ⟨Finset.univ.image u, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact hnorm i
  · intro y hy z hz hyz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    exact hoff i j fun h => hyz (h ▸ rfl)

end MathlibExt.Combinatorics.EquiangularLines
