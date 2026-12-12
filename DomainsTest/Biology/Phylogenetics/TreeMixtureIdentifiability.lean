/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.TreeMixtureIdentifiability

/-! Tests for `Domains.Biology.Phylogenetics.TreeMixtureIdentifiability`.

The star tree on three leaves (`star3`, the center `3` and the leaves `0, 1, 2`) is a binary tree:
it has a tripartition `{0} | {1} | {2}` induced by its center, so the one-tree and two-tree tuples
`(star3)`, `(star3, star3)` are in the class `𝒯(r, 3, 1)` of Definition 2.4. The Jukes–Cantor,
Kimura 2- and 3-parameter and strand symmetric models are nested (`jc ⊆ k2p ⊆ k3p ⊆ ssm ⊆ gmm`),
and all contain the identity matrix, as the source states in Section 3.
-/

open Domains.Biology.Phylogenetics.TreeMixtureIdentifiability
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (RootedPhyloTree)

namespace DomainsTest.Biology.Phylogenetics.TreeMixtureIdentifiability

/-- The star with center `3` and leaves `0, 1, 2`. -/
private def starGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3)
  symm := ⟨fun u v => by revert u v; decide⟩
  loopless := ⟨fun u => by revert u; decide⟩

private instance : DecidableRel starGraph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3)))

private lemma starGraph_isTree : starGraph.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · have h : ∀ v, starGraph.Reachable 3 v := by
      intro v
      fin_cases v
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact SimpleGraph.Reachable.refl _
    exact ⟨fun u v => (h u).symm.trans (h v)⟩
  · have : Nat.card starGraph.edgeSet = 3 := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      decide
    rw [this, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The star tree on three leaves, rooted at its center. -/
private def star3 : RootedPhyloTree (Fin 3) where
  V := Fin 4
  G := starGraph
  isTree := starGraph_isTree
  label := Fin.castSucc
  root := 3
  label_injective := Fin.castSucc_injective 3
  degree_label := by decide
  three_le_degree := by decide
  two_le_degree_root := by decide

private lemma isBinary_star3 : IsBinary star3 := by
  intro v hv
  fin_cases v
  · exact absurd ⟨(0 : Fin 3), rfl⟩ hv
  · exact absurd ⟨(1 : Fin 3), rfl⟩ hv
  · exact absurd ⟨(2 : Fin 3), rfl⟩ hv
  · decide

private lemma isolated_reachable {V : Type} {G : SimpleGraph V} {u v : V}
    (h : ∀ w, ¬ G.Adj u w) (hr : G.Reachable u v) : u = v := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons h' _ => exact absurd h' (h _)

/-- The center of the star. -/
private abbrev center : star3.V := (3 : Fin 4)

/-- Removing the edge `{w, 3}` leaves the leaf `w` alone on its side. -/
private lemma leafSide_star3 (w : Fin 3) : leafSide star3 (w.castSucc : Fin 4) center = {w} := by
  ext a
  simp only [leafSide, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have hiso : ∀ x, ¬ (starGraph.deleteEdges {s((w.castSucc : Fin 4), (3 : Fin 4))}).Adj
        w.castSucc x := by
      intro x hx
      rw [SimpleGraph.deleteEdges_adj] at hx
      obtain ⟨hadj, hne⟩ := hx
      fin_cases w <;> fin_cases x <;> simp_all [starGraph]
    exact (Fin.castSucc_injective 3 (isolated_reachable hiso h)).symm
  · rintro rfl
    exact SimpleGraph.Reachable.refl _

private lemma star3_tripartition : InducesTripartition star3 center {0} {1} {2} := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    fin_cases a <;> simp [star3, center] at ha
  · ext S
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨w4, rfl⟩ : ∃ w4 : Fin 4, w4 = w := ⟨w, rfl⟩
      have hw3 : w4 ≠ 3 := by
        rintro rfl
        simp [star3, starGraph, center] at hw
      obtain ⟨w', rfl⟩ := Fin.exists_castSucc_eq.2 hw3
      rw [leafSide_star3]
      fin_cases w' <;> simp
    · intro hS
      rcases hS with rfl | rfl | rfl
      · exact ⟨((0 : Fin 3).castSucc : Fin 4), by simp [star3, starGraph, center],
          (leafSide_star3 0).symm⟩
      · exact ⟨((1 : Fin 3).castSucc : Fin 4), by simp [star3, starGraph, center],
          (leafSide_star3 1).symm⟩
      · exact ⟨((2 : Fin 3).castSucc : Fin 4), by simp [star3, starGraph, center],
          (leafSide_star3 2).symm⟩

/-- A tuple of copies of the star tree is in the class `𝒯(r, 3, 1)`: the hypotheses of the
theorem on the class are satisfiable for `n = 3` and `k = 1`. -/
example (r : ℕ) : TripartitionClass r 3 1 (fun _ => star3) :=
  ⟨fun _ => isBinary_star3, {0}, {1}, {2}, by decide, by decide, by decide,
    fun _ => ⟨center, by simpa using star3_tripartition⟩⟩

/-- The Jukes–Cantor model is the Kimura 2-parameter model with `β = γ`. -/
example : jcModel.transition ⊆ k2pModel.transition := by
  rintro M ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a, b, b, ha, hb, hb, by linarith, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Kimura 2-parameter model is the Kimura 3-parameter model with `β = δ`. -/
example : k2pModel.transition ⊆ k3pModel.transition := by
  rintro M ⟨α, β, γ, hα, hβ, hγ, h, rfl⟩
  refine ⟨α, β, γ, β, hα, hβ, hγ, hβ, by linarith, ?_⟩
  rfl

/-- The Kimura 3-parameter model is contained in the strand symmetric model. -/
example : k3pModel.transition ⊆ ssmModel.transition := by
  rintro M ⟨α, β, γ, δ, hα, hβ, hγ, hδ, h, rfl⟩
  exact ⟨α, β, γ, δ, β, α, δ, γ, hα, hβ, hγ, hδ, hβ, hα, hδ, hγ, h, by linarith, rfl⟩

/-- The strand symmetric model is contained in the general Markov model. -/
example : ssmModel.transition ⊆ (gmmModel 4).transition := fun M hM =>
  ⟨ssmModel.nonneg_transition M hM, ssmModel.sum_transition M hM⟩

/-- The Jukes–Cantor model contains the identity matrix (`a = 1`, `b = 0`). -/
example : (1 : Matrix (Fin 4) (Fin 4) ℝ) ∈ jcModel.transition := by
  refine ⟨1, 0, by norm_num, le_rfl, by norm_num, ?_⟩
  ext i j
  simp [Matrix.one_apply]

/-- A property that holds off the hyperplane `x₀ = 0` holds generically on `ℝ`. -/
example : GenericIn (Set.univ : Set (Fin 1 → ℝ)) fun x => x 0 ≠ 0 := by
  refine ⟨{x | x 0 = 0}, ⟨{MvPolynomial.X 0}, ?_⟩, ?_, fun x _ hx => hx⟩
  · ext x
    simp
  · rintro U hU ⟨x, hxU, -⟩ hsub
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
    have hy : Function.update x 0 (x 0 + ε / 2) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      fin_cases i
      simp [Real.dist_eq, abs_of_pos (half_pos hε), half_lt_self hε]
    have h1 := hsub ⟨hball hy, Set.mem_univ _⟩
    have h0 := hsub ⟨hxU, Set.mem_univ _⟩
    simp at h1 h0
    linarith

/-! ### The cherry: the parametrization is the textbook formula -/

private lemma cherry_isTree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.connected_top, ?_⟩
  have : Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    decide
  rw [this, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The tree with two leaves joined by an edge, rooted at the leaf `0`. -/
private def cherry : RootedPhyloTree (Fin 2) where
  V := Fin 2
  G := ⊤
  isTree := cherry_isTree
  label := id
  root := 0
  label_injective := Function.injective_id
  degree_label := by decide
  three_le_degree := by decide
  two_le_degree_root := by decide

/-- The one oriented edge `0 → 1` of the cherry. -/
private def cherryEdge : DirEdge cherry :=
  ⟨((0 : Fin 2), (1 : Fin 2)), by decide, by
    show (⊤ : SimpleGraph (Fin 2)).dist 0 0 < (⊤ : SimpleGraph (Fin 2)).dist 0 1
    rw [SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.2 (by decide)]
    exact one_pos⟩

private instance : Unique (DirEdge cherry) where
  default := cherryEdge
  uniq := by
    rintro ⟨⟨u, v⟩, hadj, hdist⟩
    apply Subtype.ext
    have hdist' : (⊤ : SimpleGraph (Fin 2)).dist 0 u < (⊤ : SimpleGraph (Fin 2)).dist 0 v := hdist
    have hadj' : (⊤ : SimpleGraph (Fin 2)).Adj u v := hadj
    fin_cases u <;> fin_cases v <;> first | rfl | simp_all [SimpleGraph.dist_self]

open Classical in
/-- **The parametrization of the cherry is the textbook joint distribution**:
`ψ(x₀, x₁) = π(x₀) M(x₀, x₁)` for the root distribution `π` and the transition matrix `M` of the
edge. -/
example {κ : ℕ} (s : TreeParam κ cherry) (x : Fin 2 → Fin κ) :
    psi s x = rootOf s (x 0) * transitionOf s cherryEdge (x 0) (x 1) := by
  unfold psi
  refine (Finset.sum_eq_single (show cherry.V → Fin κ from x) ?_ ?_).trans ?_
  · intro z _ hz
    rw [ite_eq_right_iff]
    intro h
    exact absurd (funext h) hz
  · intro h
    exact (h (Finset.mem_univ _)).elim
  · have hc : ∀ a : Fin 2, x (cherry.label a) = x a := fun _ => rfl
    split_ifs with hh
    · refine congrArg (rootOf s (x cherry.root) * ·) ?_
      refine (Finset.prod_eq_single cherryEdge ?_ ?_).trans ?_
      · intro b _ hb
        exact absurd (Subsingleton.elim b cherryEdge) hb
      · intro h
        exact (h (Finset.mem_univ _)).elim
      · rfl
    · exact absurd hc hh

end DomainsTest.Biology.Phylogenetics.TreeMixtureIdentifiability
