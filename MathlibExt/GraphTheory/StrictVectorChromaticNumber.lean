/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.LovaszTheta
public import MathlibExt.Combinatorics.SimpleGraph.VectorColoring

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Order

/-!
# Strict vector chromatic number and the Lovász theta function

For a finite simple graph with at least one edge, the strict vector chromatic number
equals the Lovász theta function of its complement.

## Main results

* `SimpleGraph.strictVectorChromaticNumber_eq_lovaszTheta_compl` identifies these two infima.

The private helpers `SimpleGraph.theta_of_strict` and `SimpleGraph.strict_of_theta` identify
the feasible sets by adjoining a handle coordinate and equalizing handle components.
`SimpleGraph.compress` uses a Gram matrix square root to preserve inner products in dimension
equal to the number of vertices.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), Theorem 8.1, https://arxiv.org/abs/cs/9812008.
-/

@[expose] public section

namespace SimpleGraph

open scoped RealInnerProductSpace
open MathlibExt.Combinatorics.SimpleGraph.LovaszTheta

private theorem compress {V : Type*} [Fintype V] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : V → E) :
    ∃ u : V → EuclideanSpace ℝ (Fin (Fintype.card V)),
      ∀ i j, ⟪u i, u j⟫ = ⟪a i, a j⟫ := by
  classical
  let e := Fintype.equivFin V
  let f := a ∘ e.symm
  let M := Matrix.gram ℝ f
  open scoped MatrixOrder in
    let B := CFC.sqrt M
    have hB : B.conjTranspose = B :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
    have hBB : B * B = M := CFC.sqrt_mul_sqrt_self M (Matrix.posSemidef_gram ℝ f).nonneg
    refine ⟨fun v => WithLp.toLp 2 (B.transpose (e v)), ?_⟩
    intro i j
    rw [inner_matrix_col_col, hB, hBB]
    simp [M, f]

private theorem theta_of_strict {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℝ}
    {u : V → EuclideanSpace ℝ (Fin (Fintype.card V))}
    (hu : G.IsStrictVectorColoring k u) : k ∈ thetaFeasible Gᶜ := by
  rcases hu with ⟨hk, hnorm, hedge⟩
  let r := Real.sqrt (k - 1)
  have hr : r ^ 2 = k - 1 := Real.sq_sqrt (by linarith)
  let a : V → WithLp 2 (EuclideanSpace ℝ (Fin (Fintype.card V)) × ℝ) :=
    fun v => WithLp.toLp 2 (r • u v, 1)
  let c : WithLp 2 (EuclideanSpace ℝ (Fin (Fintype.card V)) × ℝ) :=
    WithLp.toLp 2 (0, 1)
  have ha : ∀ i j, ⟪a i, a j⟫ = r ^ 2 * ⟪u i, u j⟫ + 1 := by
    intro i j
    simp [a, WithLp.prod_inner_apply, inner_smul_left, inner_smul_right, pow_two,
      mul_assoc]
  have hn : ∀ v, ‖a v‖ ^ 2 = k := by
    intro v
    rw [← real_inner_self_eq_norm_sq, ha, real_inner_self_eq_norm_sq, hnorm, hr]
    ring
  have hc : c ≠ 0 := by
    intro h
    have h' := congrArg (fun x => (WithLp.ofLp x).2) h
    simp [c] at h'
  have hcn : ‖c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp [c]
  have hca : ∀ v, ⟪c, a v⟫ = 1 := by
    intro v
    simp [a, c, WithLp.prod_inner_apply]
  refine mem_thetaFeasible_of_finiteDimensional (by linarith) a c hc ?_ ?_
  · intro i j hij hnot
    have hij' : G.Adj i j := by
      by_contra h
      exact hnot ((compl_adj G i j).mpr ⟨hij, h⟩)
    rw [ha, hedge i j hij', hr]
    field_simp
    ring
  · intro v
    rw [cost, hca, hcn, hn]
    have hk0 : k ≠ 0 := by linarith
    field_simp
    exact le_rfl

private theorem strict_of_theta {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hE : ∃ i j, G.Adj i j) {t : ℝ} (ht : t ∈ thetaFeasible Gᶜ) :
    ∃ u, G.IsStrictVectorColoring t u := by
  classical
  rcases ht with ⟨-, d, a, c, hc, ha, hcost⟩
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hp : ∀ v, ⟪c, a v⟫ ≠ 0 := by
    intro v h
    have := hcost v
    norm_num [cost, h] at this
  have han : ∀ v, ‖a v‖ ≠ 0 := by
    intro v h
    have := hcost v
    norm_num [cost, h] at this
  let C := ‖c‖⁻¹ • c
  let x : V → EuclideanSpace ℝ (Fin d) := fun v => (‖c‖ / ⟪c, a v⟫) • a v
  have hCC : ⟪C, C⟫ = 1 := by
    simp only [C, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp
  have hCx : ∀ v, ⟪C, x v⟫ = 1 := by
    intro v
    simp only [C, x, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hp v]
  have hxnorm : ∀ v, ‖x v‖ ^ 2 ≤ t := by
    intro v
    have hden : 0 < ‖c‖ ^ 2 * ‖a v‖ ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hcn) (sq_pos_of_ne_zero (han v))
    have hb : ‖c‖ ^ 2 * ‖a v‖ ^ 2 ≤ t * ⟪c, a v⟫ ^ 2 := by
      have hv := hcost v
      rw [cost, ← mul_div_assoc, le_div_iff₀ hden] at hv
      simpa using hv
    have he : ‖x v‖ ^ 2 = ‖c‖ ^ 2 * ‖a v‖ ^ 2 / ⟪c, a v⟫ ^ 2 := by
      simp [x, norm_smul, Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
      ring
    rw [he, div_le_iff₀ (sq_pos_of_ne_zero (hp v))]
    exact hb
  have hxedge : ∀ i j, G.Adj i j → ⟪x i, x j⟫ = 0 := by
    intro i j hij
    have horth := ha hij.ne (fun h => ((compl_adj G i j).mp h).2 hij)
    simp [x, inner_smul_left, inner_smul_right, horth]
  let y : V → EuclideanSpace ℝ (Fin d) := fun v => x v - C
  have hy : ∀ i j, ⟪y i, y j⟫ = ⟪x i, x j⟫ - 1 := by
    intro i j
    change ⟪x i - C, x j - C⟫ = ⟪x i, x j⟫ - 1
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm C (x i),
      hCx, hCx, hCC]
    ring
  have ht2 : 2 ≤ t := by
    obtain ⟨i, j, hij⟩ := hE
    have h : (0 : ℝ) ≤ ⟪y i + y j, y i + y j⟫ := real_inner_self_nonneg
    rw [inner_add_left, inner_add_right, inner_add_right, hy, hy, hy, hy,
      hxedge i j hij, hxedge j i hij.symm,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    nlinarith [hxnorm i, hxnorm j]
  have ht1 : 0 < t - 1 := by linarith
  let z : V → WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ V) :=
    fun v => WithLp.toLp 2 (y v, EuclideanSpace.single v (Real.sqrt (t - ‖x v‖ ^ 2)))
  have hzn : ∀ v, ⟪z v, z v⟫ = t - 1 := by
    intro v
    simp only [z, WithLp.prod_inner_apply, hy,
      real_inner_self_eq_norm_sq, PiLp.norm_single, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (sub_nonneg.mpr (hxnorm v))]
    ring
  have hze : ∀ i j, G.Adj i j → ⟪z i, z j⟫ = -1 := by
    intro i j hij
    simp [z, WithLp.prod_inner_apply, hy, hxedge i j hij,
      EuclideanSpace.inner_single_left, Ne.symm hij.ne]
  let w := fun v => (Real.sqrt (t - 1))⁻¹ • z v
  have hw : ∀ i j, ⟪w i, w j⟫ = ⟪z i, z j⟫ / (t - 1) := by
    intro i j
    simp only [w, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt ht1.le]
    ring
  obtain ⟨u, hu⟩ := compress w
  refine ⟨u, by linarith, ?_, ?_⟩
  · intro v
    have hn : ‖u v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hu, hw, hzn]
      exact div_self ht1.ne'
    nlinarith [norm_nonneg (u v)]
  · intro i j hij
    rw [hu, hw, hze i j hij]

/-- For a finite simple graph with at least one edge, the strict vector chromatic number
equals the Lovász theta function of the complement: `χ_sv(G) = ϑ(Ḡ)`.

Source: D. Karger, R. Motwani, M. Sudan, "Approximate Graph Coloring by Semidefinite
Programming", Journal of the ACM 45 (1998), Theorem 8.1, https://arxiv.org/abs/cs/9812008. -/
public theorem strictVectorChromaticNumber_eq_lovaszTheta_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hE : ∃ i j, G.Adj i j) :
    G.strictVectorChromaticNumber =
      MathlibExt.Combinatorics.SimpleGraph.LovaszTheta.lovaszTheta Gᶜ := by
  unfold strictVectorChromaticNumber lovaszTheta
  congr 1
  ext k
  exact ⟨fun ⟨u, hu⟩ => theta_of_strict hu, strict_of_theta hE⟩

end SimpleGraph
