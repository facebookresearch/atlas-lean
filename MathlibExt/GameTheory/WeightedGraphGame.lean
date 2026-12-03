/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BondarevaShapley
public import MathlibExt.GameTheory.ShapleyValueFormula
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Weighted graph games

The worth of a coalition is the sum of the weights of its internal edges. The Shapley
payment at a vertex is half its total incident weight. Splitting the total incident
weight into internal and crossing contributions characterizes the core by nonnegative cuts.

## References

- X. Deng and C. H. Papadimitriou, *On the Complexity of Cooperative Solution Concepts*,
  Mathematics of Operations Research 19 (1994), 257–266, §1, Theorem 1 and Lemmas 1–2,
  [doi:10.1287/moor.19.2.257](https://doi.org/10.1287/moor.19.2.257).
  The source uses integer weights; the cut and payment identities also hold over `ℝ`.
-/

@[expose] public section

namespace MathlibExt.GameTheory.GraphGame

open ShapleyValue BondarevaShapleyWanted
open scoped BigOperators

/-- An undirected real-weighted graph with no loops, as a symmetric weight function with zero
on the diagonal. Absent edges have weight zero; negative weights are allowed. -/
structure WeightedGraph (Vertex : Type*) where
  /-- The weight between two vertices, with zero for absent edges. -/
  weight : Vertex → Vertex → ℝ
  /-- The two orientations of an edge have equal weight. -/
  weight_symm : ∀ i j, weight i j = weight j i
  /-- A loop contributes no weight. -/
  weight_self : ∀ i, weight i i = 0

variable {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]

namespace WeightedGraph

/-- The total weight of the edges internal to `S`. The sum over ordered pairs counts each
undirected edge twice; division by two counts it once. -/
noncomputable def coalitionWorth (G : WeightedGraph Vertex) (S : Finset Vertex) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, G.weight i j) / 2

/-- The total weight of the edges crossing from `S` to its complement. Each crossing edge is
counted once, at its endpoint in `S`. -/
def cutWeight (G : WeightedGraph Vertex) (S : Finset Vertex) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ Sᶜ, G.weight i j

/-- The payoff that divides each edge's weight equally between its two endpoints. -/
noncomputable def halfDegree (G : WeightedGraph Vertex) (i : Vertex) : ℝ :=
  (∑ j, G.weight i j) / 2

/-- The transferable-utility cooperative game obtained by valuing a coalition at the total
weight of its internal edges. -/
noncomputable def toGame (G : WeightedGraph Vertex) : CoopGame Vertex := by
  classical
  exact ⟨fun S => G.coalitionWorth S.toFinset, by simp [coalitionWorth]⟩

omit [DecidableEq Vertex] in
/-- The worth in the cooperative game agrees with the internal-weight sum on finite coalitions. -/
@[simp] theorem toGame_charFun_coe (G : WeightedGraph Vertex) (S : Finset Vertex) :
    G.toGame.charFun (S : Set Vertex) = G.coalitionWorth S := by
  classical
  simp [toGame]

omit [DecidableEq Vertex] in
/-- The grand coalition's worth is the internal weight of the whole graph. -/
@[simp] theorem toGame_charFun_univ (G : WeightedGraph Vertex) :
    G.toGame.charFun Set.univ = G.coalitionWorth Finset.univ := by
  simpa only [Finset.coe_univ] using G.toGame_charFun_coe Finset.univ

/-- The total crossing weight is unchanged when the two sides of the cut are exchanged. -/
theorem cutWeight_compl (G : WeightedGraph Vertex) (S : Finset Vertex) :
    G.cutWeight Sᶜ = G.cutWeight S := by
  simp only [cutWeight, compl_compl]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ G.weight_symm j i

/-- The half-degree payoffs within a coalition equal its internal weight plus half the weight
of its cut. Internal edges pay both endpoints and crossing edges pay only one. -/
theorem sum_halfDegree (G : WeightedGraph Vertex) (S : Finset Vertex) :
    ∑ i ∈ S, G.halfDegree i = G.coalitionWorth S + G.cutWeight S / 2 := by
  simp only [halfDegree, coalitionWorth, cutWeight, ← Finset.sum_div, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_sum_compl S (G.weight i)).symm

omit [DecidableEq Vertex] in
/-- The half-degree payoffs sum to the grand coalition's worth. -/
theorem sum_halfDegree_univ (G : WeightedGraph Vertex) :
    ∑ i, G.halfDegree i = G.toGame.charFun Set.univ := by
  classical
  rw [G.sum_halfDegree]
  simp [cutWeight]

/-- The grand worth is the sum of the two internal weights and the cut weight. -/
theorem coalitionWorth_univ (G : WeightedGraph Vertex) (S : Finset Vertex) :
    G.toGame.charFun Set.univ =
      G.coalitionWorth S + G.coalitionWorth Sᶜ + G.cutWeight S := by
  rw [← G.sum_halfDegree_univ, ← Finset.sum_add_sum_compl S G.halfDegree,
    G.sum_halfDegree S, G.sum_halfDegree Sᶜ, G.cutWeight_compl]
  ring

/-- The half-degree payoff is a core allocation exactly when every cut has nonnegative
weight. In either case the half-degree payoff is efficient; each coalition inequality depends
only on the sign of its cut. -/
theorem isCoreAllocation_halfDegree_iff (G : WeightedGraph Vertex) :
    IsCoreAllocation G.toGame G.halfDegree ↔ ∀ S : Finset Vertex, 0 ≤ G.cutWeight S := by
  constructor
  · intro h S
    have hc := h.2 S
    rw [G.toGame_charFun_coe, G.sum_halfDegree] at hc
    linarith
  · intro h
    refine ⟨G.sum_halfDegree_univ, fun S ↦ ?_⟩
    rw [G.toGame_charFun_coe, G.sum_halfDegree]
    linarith [h S]

/-- A finite weighted graph game has a nonempty core if and only if every cut has
nonnegative weight. A negative cut contradicts the two coalition inequalities on its sides. -/
theorem exists_isCoreAllocation_iff (G : WeightedGraph Vertex) :
    (∃ x, IsCoreAllocation G.toGame x) ↔ ∀ S : Finset Vertex, 0 ≤ G.cutWeight S := by
  constructor
  · rintro ⟨x, hx⟩ S
    have hS := hx.2 S
    have hC := hx.2 (Sᶜ)
    rw [G.toGame_charFun_coe] at hS hC
    have hsum := Finset.sum_add_sum_compl S x
    have hworth := G.coalitionWorth_univ S
    linarith [hx.1]
  · intro h
    exact ⟨G.halfDegree, G.isCoreAllocation_halfDegree_iff.mpr h⟩

private noncomputable def edgeUnit (i j : Vertex) : CoopGame Vertex := by
  classical
  exact ⟨fun S ↦ if i ∈ S ∧ j ∈ S then 1 else 0, by simp⟩

private theorem shapleyFormula_edgeUnit {i j : Vertex} (hij : i ≠ j) (k : Vertex) :
    shapleyFormula (edgeUnit i j) k = if k = i ∨ k = j then 1 / 2 else 0 := by
  classical
  let σ : Equiv.Perm Vertex := Equiv.swap i j
  have hi : σ i = j := Equiv.swap_apply_left i j
  have hj : σ j = i := Equiv.swap_apply_right i j
  have himage (S : Set Vertex) (a b : Vertex) (hab : σ a = b) : b ∈ σ '' S ↔ a ∈ S := by
    constructor
    · rintro ⟨c, hc, hcb⟩
      have hca : c = a := σ.injective (hcb.trans hab.symm)
      exact hca ▸ hc
    · intro h
      exact ⟨a, h, hab⟩
  have hsym : ∀ S : Set Vertex, (edgeUnit i j).charFun (σ '' S) = (edgeUnit i j).charFun S := by
    intro S
    simp only [edgeUnit, himage S j i hj, himage S i j hi, and_comm]
  have heq := shapleyFormula_isSymmetric σ (edgeUnit i j) hsym i
  rw [hi] at heq
  have hnull (l : Vertex) (hli : l ≠ i) (hlj : l ≠ j) :
      shapleyFormula (edgeUnit i j) l = 0 := by
    apply shapleyFormula_satisfiesNullPlayerAxiom
    intro S _
    simp [edgeUnit, Ne.symm hli, Ne.symm hlj]
  have heff := shapleyFormula_isEfficient (edgeUnit i j)
  have hv : (edgeUnit i j).charFun Set.univ = 1 := by simp [edgeUnit]
  rw [hv] at heff
  have hsum : ∑ l, shapleyFormula (edgeUnit i j) l =
      shapleyFormula (edgeUnit i j) i + shapleyFormula (edgeUnit i j) j := by
    rw [← Finset.sum_pair hij]
    refine (Finset.sum_subset (Finset.subset_univ ({i, j} : Finset Vertex)) ?_).symm
    intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    exact hnull l hl.1 hl.2
  have hleft : shapleyFormula (edgeUnit i j) i = 1 / 2 := by linarith
  have hright : shapleyFormula (edgeUnit i j) j = 1 / 2 := heq.trans hleft
  by_cases hki : k = i
  · simp [hki, hleft]
  by_cases hkj : k = j
  · simp [hkj, hright]
  simp [hki, hkj, hnull k hki hkj]

private def evaluation (S : Set Vertex) : CoopGame Vertex →ₗ[ℝ] ℝ where
  toFun v := v.charFun S
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq Vertex] in
private theorem toGame_eq_edgeSum (G : WeightedGraph Vertex) :
    G.toGame = (1 / 2 : ℝ) • ∑ i, ∑ j, G.weight i j • edgeUnit i j := by
  classical
  ext S
  change G.coalitionWorth S.toFinset = evaluation S
    ((1 / 2 : ℝ) • ∑ i, ∑ j, G.weight i j • edgeUnit i j)
  simp only [map_sum, map_smul, smul_eq_mul]
  have hev (i j : Vertex) : evaluation S (edgeUnit i j) =
      if i ∈ S ∧ j ∈ S then 1 else 0 := by rfl
  simp_rw [hev]
  have hsum : (∑ i, ∑ j, G.weight i j * (if i ∈ S ∧ j ∈ S then 1 else 0)) =
      ∑ i ∈ S.toFinset, ∑ j ∈ S.toFinset, G.weight i j := by
    have hfin : S.toFinset = Finset.univ.filter (· ∈ S) := by ext k; simp
    rw [hfin]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi, true_and, ite_true]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j ∈ S <;> simp [hj]
    · simp [hi]
  rw [hsum]
  simp only [coalitionWorth]
  ring

/-- In a finite undirected loopless weighted graph game, the Shapley payoff of each vertex is
one half of its total incident weight. Each edge is shared equally by its two endpoints. -/
theorem shapleyFormula_toGame (G : WeightedGraph Vertex) :
    shapleyFormula G.toGame = G.halfDegree := by
  classical
  funext k
  let eval : (Vertex → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  change eval (shapleyFormula G.toGame) = G.halfDegree k
  have heval (v : CoopGame Vertex) : eval (shapleyFormula v) = shapleyFormula v k := rfl
  rw [G.toGame_eq_edgeSum]
  simp only [map_sum, map_smul, smul_eq_mul, heval]
  have hterm (i j : Vertex) : G.weight i j * shapleyFormula (edgeUnit i j) k =
      (if k = i then G.weight i j / 2 else 0) + (if k = j then G.weight i j / 2 else 0) := by
    by_cases h : i = j
    · subst j
      simp [G.weight_self]
    rw [shapleyFormula_edgeUnit h]
    by_cases hi : k = i
    · subst k
      simp [h, div_eq_mul_inv]
    by_cases hj : k = j
    · subst k
      simp [Ne.symm h, div_eq_mul_inv]
    simp [hi, hj]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hleft : (∑ i, ∑ j, if k = i then G.weight i j / 2 else 0) =
      ∑ j, G.weight k j / 2 := by
    rw [Finset.sum_comm]
    simp
  have hright : (∑ i, ∑ j, if k = j then G.weight i j / 2 else 0) =
      ∑ i, G.weight i k / 2 := by simp
  rw [hleft, hright]
  simp only [halfDegree, ← Finset.sum_div]
  have hswap : (∑ i, G.weight i k) = ∑ i, G.weight k i :=
    Finset.sum_congr rfl fun i _ ↦ G.weight_symm i k
  rw [hswap]
  ring

/-- The Shapley payoff is in the core of the graph game exactly when every cut has
nonnegative weight. -/
theorem isCoreAllocation_shapleyFormula_iff (G : WeightedGraph Vertex) :
    IsCoreAllocation G.toGame (shapleyFormula G.toGame) ↔
      ∀ S : Finset Vertex, 0 ≤ G.cutWeight S := by
  rw [G.shapleyFormula_toGame, G.isCoreAllocation_halfDegree_iff]

/-- The solution concepts of the cooperative game of a finite undirected loopless graph with
real edge weights. Each coalition is worth the total weight of its internal edges, each
vertex's Shapley payoff is half its incident weight, and the core is nonempty exactly when
no cut has negative weight, or equivalently when the Shapley payoff belongs to the core. -/
theorem solution_concepts (G : WeightedGraph Vertex) :
    (∀ S : Finset Vertex, G.toGame.charFun (S : Set Vertex) = G.coalitionWorth S) ∧
      shapleyFormula G.toGame = G.halfDegree ∧
      ((∃ x, IsCoreAllocation G.toGame x) ↔ ∀ S : Finset Vertex, 0 ≤ G.cutWeight S) ∧
      ((∀ S : Finset Vertex, 0 ≤ G.cutWeight S) ↔
        IsCoreAllocation G.toGame (shapleyFormula G.toGame)) :=
  ⟨G.toGame_charFun_coe, G.shapleyFormula_toGame, G.exists_isCoreAllocation_iff,
    G.isCoreAllocation_shapleyFormula_iff.symm⟩

end WeightedGraph
end MathlibExt.GameTheory.GraphGame
