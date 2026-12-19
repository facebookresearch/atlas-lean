/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.CartesianGraphCPCompletion
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Cartesian Laplacian as a Kronecker sum, and CP energy via factor Grams

For finite simple graphs on all three axes, the Laplacian of the Cartesian (box) product graph
is the Kronecker sum of the axis Laplacians, and the Dirichlet energy of a canonical polyadic
(CP) fit is a sum over pairs of components of three Hadamard products of factor Grams, keeping
all cross-component terms (`CartesianGraphCPCompletion.cartesian_lapMatrix_and_cp_energy`).

Source: Z. Li, T. Song, J. Yong and R. Kuang, *Imputation of spatially-resolved transcriptomes
by graph-regularized tensor completion*, PLOS Computational Biology 17 (2021), e1008218,
Proposition 1, equations (1)–(13), and S1 File.
-/

@[expose] public section

open Matrix
open scoped BigOperators Kronecker

namespace CartesianGraphCPCompletion

private theorem sum_swap_single_double {r : ℕ} {ι : Type*} [Fintype ι]
    (G : ι → Fin r → Fin r → ℝ) :
    (∑ i, ∑ s, ∑ t, G i s t) = (∑ s, ∑ t, ∑ i, G i s t) := by
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun s _ => Finset.sum_comm)

private theorem boxProd_lapMatrix {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] :
    (G □ H).lapMatrix ℝ = G.lapMatrix ℝ ⊗ₖ 1 + 1 ⊗ₖ H.lapMatrix ℝ := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [SimpleGraph.degree_boxProd]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂
  · subst ha; subst hb
    simp only [ite_true, SimpleGraph.irrefl, ite_false]
    push_cast
    ring
  · simp only [ha, hb, Prod.mk.injEq, and_true, and_false,
      ite_true, ite_false, SimpleGraph.boxProd_adj, false_or,
      SimpleGraph.irrefl, mul_zero, zero_add, sub_zero]
    split_ifs <;> ring
  · simp only [ha, hb, Prod.mk.injEq, and_true, and_false,
      ite_true, ite_false, SimpleGraph.boxProd_adj, or_false,
      SimpleGraph.irrefl, mul_one, zero_mul, add_zero, sub_zero]
  · simp only [ha, hb, Prod.mk.injEq, and_false,
      ite_false, SimpleGraph.boxProd_adj, or_false,
      mul_zero, zero_mul, add_zero, sub_zero]

private theorem energy_kronecker_x {p y x r : ℕ} (Gx : SimpleGraph (Fin x))
    [DecidableRel Gx.Adj] (A : Factor p r) (B : Factor y r) (C : Factor x r) :
    (∑ u, ∑ w, (Gx.lapMatrix ℝ ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ
      (1 : Matrix (Fin p) (Fin p) ℝ))) u w * (fit A B C u * fit A B C w))
      = ∑ s, ∑ t, ((Aᵀ * A) ⊙ (Bᵀ * B) ⊙ (Cᵀ * (Gx.lapMatrix ℝ * C))) s t := by
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hap : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p) (cx' : Fin x) (bv' : Fin y)
      (ap' : Fin p),
      Gx.lapMatrix ℝ cx cx' * ((if bv = bv' then (1 : ℝ) else 0) *
        (if ap = ap' then 1 else 0)) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap'))
      = (if ap = ap' then (1 : ℝ) else 0) * (Gx.lapMatrix ℝ cx cx' *
        ((if bv = bv' then 1 else 0) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap')))) := by
    intro cx bv ap cx' bv' ap'
    ring
  simp only [hap, Finset.sum_boole_mul, Finset.mem_univ, ite_true]
  have hby : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p) (cx' : Fin x) (bv' : Fin y),
      Gx.lapMatrix ℝ cx cx' * ((if bv = bv' then (1 : ℝ) else 0) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap)))
      = (if bv = bv' then (1 : ℝ) else 0) * (Gx.lapMatrix ℝ cx cx' *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap))) := by
    intro cx bv ap cx' bv'
    ring
  simp only [hby, Finset.sum_boole_mul, Finset.mem_univ, ite_true]
  simp only [fit]
  simp only [Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  have sw1 : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p),
      (∑ cx', ∑ s, ∑ t, Gx.lapMatrix ℝ cx cx' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv t) * C cx' t)))
      = (∑ s, ∑ t, ∑ cx', Gx.lapMatrix ℝ cx cx' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv t) * C cx' t))) :=
    fun cx bv ap => sum_swap_single_double _
  have sw2 : ∀ (cx : Fin x) (bv : Fin y),
      (∑ ap, ∑ s, ∑ t, ∑ cx', Gx.lapMatrix ℝ cx cx' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv t) * C cx' t)))
      = (∑ s, ∑ t, ∑ ap, ∑ cx', Gx.lapMatrix ℝ cx cx' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv t) * C cx' t))) :=
    fun cx bv => sum_swap_single_double _
  have sw3 : ∀ (cx : Fin x),
      (∑ bv, ∑ s, ∑ t, ∑ ap, ∑ cx', Gx.lapMatrix ℝ cx cx' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv t) * C cx' t)))
      = (∑ s, ∑ t, ∑ bv, ∑ ap, ∑ cx', Gx.lapMatrix ℝ cx cx' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv t) * C cx' t))) :=
    fun cx => sum_swap_single_double _
  have sw4 : (∑ cx, ∑ s, ∑ t, ∑ bv, ∑ ap, ∑ cx', Gx.lapMatrix ℝ cx cx' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv t) * C cx' t)))
      = (∑ s, ∑ t, ∑ cx, ∑ bv, ∑ ap, ∑ cx', Gx.lapMatrix ℝ cx cx' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv t) * C cx' t))) :=
    sum_swap_single_double _
  simp only [sw1, sw2, sw3, sw4]
  have hcomm : ∀ (s t : Fin r),
      ((Aᵀ * A) ⊙ (Bᵀ * B) ⊙ (Cᵀ * (Gx.lapMatrix ℝ * C))) s t
      = (Cᵀ * (Gx.lapMatrix ℝ * C)) s t * (((Bᵀ * B) s t) * ((Aᵀ * A) s t)) := by
    intro s t
    simp only [Matrix.hadamard_apply]
    ring
  simp only [hcomm, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Fintype.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro cx _
  apply Finset.sum_congr rfl; intro bv _
  apply Finset.sum_congr rfl; intro ap _
  apply Finset.sum_congr rfl; intro cx' _
  ring

private theorem energy_kronecker_y {p y x r : ℕ} (Gy : SimpleGraph (Fin y))
    [DecidableRel Gy.Adj] (A : Factor p r) (B : Factor y r) (C : Factor x r) :
    (∑ u, ∑ w, ((1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ (Gy.lapMatrix ℝ ⊗ₖ
      (1 : Matrix (Fin p) (Fin p) ℝ))) u w * (fit A B C u * fit A B C w))
      = ∑ s, ∑ t, ((Aᵀ * A) ⊙ (Bᵀ * (Gy.lapMatrix ℝ * B)) ⊙ (Cᵀ * C)) s t := by
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hap : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p) (cx' : Fin x) (bv' : Fin y)
      (ap' : Fin p),
      (if cx = cx' then (1 : ℝ) else 0) *
        ((Gy.lapMatrix ℝ bv bv') * (if ap = ap' then 1 else 0)) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap'))
      = (if ap = ap' then (1 : ℝ) else 0) *
        (((if cx = cx' then 1 else 0) * (Gy.lapMatrix ℝ bv bv')) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap'))) := by
    intro cx bv ap cx' bv' ap'
    ring
  simp only [hap, Finset.sum_boole_mul, Finset.mem_univ, ite_true]
  have hswap : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p),
      (∑ cx', ∑ bv', (((if cx = cx' then (1 : ℝ) else 0) *
        (Gy.lapMatrix ℝ bv bv')) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap))))
      = (∑ bv', ∑ cx', (((if cx = cx' then (1 : ℝ) else 0) *
        (Gy.lapMatrix ℝ bv bv')) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap)))) :=
    fun cx bv ap => Finset.sum_comm
  simp only [hswap]
  have hcx : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p) (bv' : Fin y) (cx' : Fin x),
      (((if cx = cx' then (1 : ℝ) else 0) * (Gy.lapMatrix ℝ bv bv')) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap)))
      = (if cx = cx' then (1 : ℝ) else 0) * ((Gy.lapMatrix ℝ bv bv') *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap))) := by
    intro cx bv ap bv' cx'
    ring
  simp only [hcx, Finset.sum_boole_mul, Finset.mem_univ, ite_true]
  simp only [fit]
  simp only [Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  have sw1 : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p),
      (∑ bv', ∑ s, ∑ t, Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t)))
      = (∑ s, ∑ t, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t))) :=
    fun cx bv ap => sum_swap_single_double _
  have sw2 : ∀ (cx : Fin x) (bv : Fin y),
      (∑ ap, ∑ s, ∑ t, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t)))
      = (∑ s, ∑ t, ∑ ap, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t))) :=
    fun cx bv => sum_swap_single_double _
  have sw3 : ∀ (cx : Fin x),
      (∑ bv, ∑ s, ∑ t, ∑ ap, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t)))
      = (∑ s, ∑ t, ∑ bv, ∑ ap, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t))) :=
    fun cx => sum_swap_single_double _
  have sw4 : (∑ cx, ∑ s, ∑ t, ∑ bv, ∑ ap, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t)))
      = (∑ s, ∑ t, ∑ cx, ∑ bv, ∑ ap, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t))) :=
    sum_swap_single_double _
  simp only [sw1, sw2, sw3, sw4]
  have hpost : ∀ (s : Fin r) (t : Fin r) (cx : Fin x),
      (∑ bv, ∑ ap, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t)))
      = (∑ ap, ∑ bv, ∑ bv', Gy.lapMatrix ℝ bv bv' *
        (((A ap s * B bv s) * C cx s) * ((A ap t * B bv' t) * C cx t))) :=
    fun s t cx => Finset.sum_comm
  simp only [hpost]
  have hcomm : ∀ (s t : Fin r),
      ((Aᵀ * A) ⊙ (Bᵀ * (Gy.lapMatrix ℝ * B)) ⊙ (Cᵀ * C)) s t
      = (Cᵀ * C) s t * (((Aᵀ * A) s t) * ((Bᵀ * (Gy.lapMatrix ℝ * B)) s t)) := by
    intro s t
    simp only [Matrix.hadamard_apply]
    ring
  simp only [hcomm, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro cx _
  apply Finset.sum_congr rfl; intro ap _
  apply Finset.sum_congr rfl; intro bv _
  apply Finset.sum_congr rfl; intro bv' _
  ring

private theorem energy_kronecker_p {p y x r : ℕ} (Gp : SimpleGraph (Fin p))
    [DecidableRel Gp.Adj] (A : Factor p r) (B : Factor y r) (C : Factor x r) :
    (∑ u, ∑ w, ((1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ
      (Gp.lapMatrix ℝ))) u w * (fit A B C u * fit A B C w))
      = ∑ s, ∑ t, ((Aᵀ * (Gp.lapMatrix ℝ * A)) ⊙ (Bᵀ * B) ⊙ (Cᵀ * C)) s t := by
  simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  have hswap1 : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p) (cx' : Fin x),
      (∑ bv', ∑ ap', ((if cx = cx' then (1 : ℝ) else 0) *
        ((if bv = bv' then 1 else 0) * (Gp.lapMatrix ℝ ap ap'))) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap')))
      = (∑ ap', ∑ bv', ((if cx = cx' then (1 : ℝ) else 0) *
        ((if bv = bv' then 1 else 0) * (Gp.lapMatrix ℝ ap ap'))) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap'))) :=
    fun cx bv ap cx' => Finset.sum_comm
  simp only [hswap1]
  have hbv : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p) (cx' : Fin x) (ap' : Fin p)
      (bv' : Fin y),
      ((if cx = cx' then (1 : ℝ) else 0) *
        ((if bv = bv' then 1 else 0) * (Gp.lapMatrix ℝ ap ap'))) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap'))
      = (if bv = bv' then (1 : ℝ) else 0) *
        ((((if cx = cx' then 1 else 0)) * (Gp.lapMatrix ℝ ap ap')) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv', ap'))) := by
    intro cx bv ap cx' ap' bv'
    ring
  simp only [hbv, Finset.sum_boole_mul, Finset.mem_univ, ite_true]
  have hswap2 : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p),
      (∑ cx', ∑ ap', (((if cx = cx' then (1 : ℝ) else 0)) *
        (Gp.lapMatrix ℝ ap ap')) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv, ap')))
      = (∑ ap', ∑ cx', (((if cx = cx' then (1 : ℝ) else 0)) *
        (Gp.lapMatrix ℝ ap ap')) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv, ap'))) :=
    fun cx bv ap => Finset.sum_comm
  simp only [hswap2]
  have hcx : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p) (ap' : Fin p) (cx' : Fin x),
      ((((if cx = cx' then (1 : ℝ) else 0)) * (Gp.lapMatrix ℝ ap ap')) *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv, ap')))
      = (if cx = cx' then (1 : ℝ) else 0) * ((Gp.lapMatrix ℝ ap ap') *
        (fit A B C (cx, bv, ap) * fit A B C (cx', bv, ap'))) := by
    intro cx bv ap ap' cx'
    ring
  simp only [hcx, Finset.sum_boole_mul, Finset.mem_univ, ite_true]
  simp only [fit]
  simp only [Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  have sw1 : ∀ (cx : Fin x) (bv : Fin y) (ap : Fin p),
      (∑ ap', ∑ s, ∑ t, Gp.lapMatrix ℝ ap ap' *
        (((A ap s * B bv s) * C cx s) * ((A ap' t * B bv t) * C cx t)))
      = (∑ s, ∑ t, ∑ ap', Gp.lapMatrix ℝ ap ap' *
        (((A ap s * B bv s) * C cx s) * ((A ap' t * B bv t) * C cx t))) :=
    fun cx bv ap => sum_swap_single_double _
  have sw2 : ∀ (cx : Fin x) (bv : Fin y),
      (∑ ap, ∑ s, ∑ t, ∑ ap', Gp.lapMatrix ℝ ap ap' *
        (((A ap s * B bv s) * C cx s) * ((A ap' t * B bv t) * C cx t)))
      = (∑ s, ∑ t, ∑ ap, ∑ ap', Gp.lapMatrix ℝ ap ap' *
        (((A ap s * B bv s) * C cx s) * ((A ap' t * B bv t) * C cx t))) :=
    fun cx bv => sum_swap_single_double _
  have sw3 : ∀ (cx : Fin x),
      (∑ bv, ∑ s, ∑ t, ∑ ap, ∑ ap', Gp.lapMatrix ℝ ap ap' *
        (((A ap s * B bv s) * C cx s) * ((A ap' t * B bv t) * C cx t)))
      = (∑ s, ∑ t, ∑ bv, ∑ ap, ∑ ap', Gp.lapMatrix ℝ ap ap' *
        (((A ap s * B bv s) * C cx s) * ((A ap' t * B bv t) * C cx t))) :=
    fun cx => sum_swap_single_double _
  have sw4 : (∑ cx, ∑ s, ∑ t, ∑ bv, ∑ ap, ∑ ap', Gp.lapMatrix ℝ ap ap' *
        (((A ap s * B bv s) * C cx s) * ((A ap' t * B bv t) * C cx t)))
      = (∑ s, ∑ t, ∑ cx, ∑ bv, ∑ ap, ∑ ap', Gp.lapMatrix ℝ ap ap' *
        (((A ap s * B bv s) * C cx s) * ((A ap' t * B bv t) * C cx t))) :=
    sum_swap_single_double _
  simp only [sw1, sw2, sw3, sw4]
  have hcomm : ∀ (s t : Fin r),
      ((Aᵀ * (Gp.lapMatrix ℝ * A)) ⊙ (Bᵀ * B) ⊙ (Cᵀ * C)) s t
      = (Cᵀ * C) s t * (((Bᵀ * B) s t) * ((Aᵀ * (Gp.lapMatrix ℝ * A)) s t)) := by
    intro s t
    simp only [Matrix.hadamard_apply]
    ring
  simp only [hcomm, Matrix.mul_apply, Matrix.transpose_apply]
  simp only [Fintype.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro t _
  apply Finset.sum_congr rfl; intro cx _
  apply Finset.sum_congr rfl; intro bv _
  apply Finset.sum_congr rfl; intro ap _
  apply Finset.sum_congr rfl; intro ap' _
  ring

open Classical in
private theorem energy_eq_double_sum {p y x : ℕ} (G : SimpleGraph (Vertex p y x))
    (v : Vertex p y x → ℝ) :
    energy G v = ∑ u, ∑ w, G.lapMatrix ℝ u w * (v u * v w) := by
  simp only [energy, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro u _
  apply Finset.sum_congr rfl; intro w _
  ring

open Classical in
/-- **Cartesian product Laplacian and the Dirichlet energy of a CP fit.** Let $G_p$, $G_y$, $G_x$ be
finite simple graphs on $p$, $y$, $x$ vertices, with real Laplacians $L_p$, $L_y$, $L_x$, and let
$A$, $B$, $C$ be real factor matrices whose rows are indexed by the vertices of $G_p$, $G_y$, $G_x$,
respectively, and which have the same $r$ component columns. For finite simple graphs on all three
axes, the Cartesian product Laplacian is a Kronecker sum, and the Dirichlet energy of a CP fit is a
sum over *pairs of components* of three Hadamard products, one per axis, each using that axis's
Laplacian-weighted factor Gram matrix and the ordinary factor Gram matrices of the other two axes;
cross-component terms are retained. These identities of the product Laplacian and of the unhalved
Dirichlet energy do not require nonnegativity of the factors. -/
public theorem cartesian_lapMatrix_and_cp_energy {p y x r : ℕ} (Gp : SimpleGraph (Fin p))
    (Gy : SimpleGraph (Fin y)) (Gx : SimpleGraph (Fin x))
    (A : Factor p r) (B : Factor y r) (C : Factor x r) :
    let G := Gx □ (Gy □ Gp)
    let Lx := Gx.lapMatrix ℝ
    let Ly := Gy.lapMatrix ℝ
    let Lp := Gp.lapMatrix ℝ
    let Ix : Matrix (Fin x) (Fin x) ℝ := 1
    let Iy : Matrix (Fin y) (Fin y) ℝ := 1
    let Ip : Matrix (Fin p) (Fin p) ℝ := 1
    let Φp := Aᵀ * A
    let Φy := Bᵀ * B
    let Φx := Cᵀ * C
    let Θp := Aᵀ * (Lp * A)
    let Θy := Bᵀ * (Ly * B)
    let Θx := Cᵀ * (Lx * C)
    let z := fit A B C
    G.lapMatrix ℝ = Lx ⊗ₖ (Iy ⊗ₖ Ip) + Ix ⊗ₖ (Ly ⊗ₖ Ip) + Ix ⊗ₖ (Iy ⊗ₖ Lp) ∧
      energy G z = ∑ s, ∑ t, (Θp ⊙ Φy ⊙ Φx + Φp ⊙ Θy ⊙ Φx + Φp ⊙ Φy ⊙ Θx) s t := by
  have h1 : (Gx □ (Gy □ Gp)).lapMatrix ℝ
      = Gx.lapMatrix ℝ ⊗ₖ 1 + 1 ⊗ₖ (Gy □ Gp).lapMatrix ℝ :=
    boxProd_lapMatrix _ _
  have h2 : (Gy □ Gp).lapMatrix ℝ
      = Gy.lapMatrix ℝ ⊗ₖ 1 + 1 ⊗ₖ Gp.lapMatrix ℝ :=
    boxProd_lapMatrix _ _
  have hI : (1 : Matrix (Fin y × Fin p) (Fin y × Fin p) ℝ) = 1 ⊗ₖ 1 :=
    one_kronecker_one.symm
  have hL : (Gx □ (Gy □ Gp)).lapMatrix ℝ
      = (Gx.lapMatrix ℝ ⊗ₖ ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ
          (1 : Matrix (Fin p) (Fin p) ℝ)))
        + ((1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ
          (Gy.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)))
        + ((1 : Matrix (Fin x) (Fin x) ℝ) ⊗ₖ
          ((1 : Matrix (Fin y) (Fin y) ℝ) ⊗ₖ (Gp.lapMatrix ℝ))) := by
    rw [h1, h2, kronecker_add, hI, add_assoc]
  refine ⟨?_, ?_⟩
  · exact hL
  · rw [energy_eq_double_sum, hL]
    simp only [Matrix.add_apply]
    simp only [add_mul]
    simp only [Finset.sum_add_distrib]
    rw [energy_kronecker_x, energy_kronecker_y, energy_kronecker_p]
    abel

end CartesianGraphCPCompletion
