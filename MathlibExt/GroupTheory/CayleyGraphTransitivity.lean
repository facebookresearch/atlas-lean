/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.Combinatorics.SimpleGraph.VertexTransitive

/-! # The regular action on a Cayley graph -/

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

variable {G : Type*} [Group G]

/-- **Left translations of a Cayley graph.** For a group `G` and a subset `S ⊆ G`, left
translation `x ↦ g * x` by `g ∈ G` is an automorphism of the undirected Cayley graph
`mulCayley S`, in which distinct vertices `x` and `x * s` are adjacent for each `s ∈ S`. Sending
`g` to this automorphism is a group homomorphism from `G` to the automorphism group of the graph,
whose product is composition. Neither finiteness nor a generating set is needed (derived here). -/
def mulCayleyLeftTranslation (S : Set G) : G →* (mulCayley S ≃g mulCayley S) where
  toFun g :=
    { toEquiv := Equiv.mulLeft g
      map_rel_iff' := mulCayley_adj_mul_iff_right }
  map_one' := RelIso.ext fun x ↦ one_mul x
  map_mul' g h := RelIso.ext fun x ↦ mul_assoc g h x

/-- The left-translation automorphism acts on a vertex by multiplication on the left. -/
@[simp] theorem mulCayleyLeftTranslation_apply (S : Set G) (g x : G) :
    mulCayleyLeftTranslation S g x = g * x := rfl

private theorem adj_iff_inv_mul_mem (S : Set G) (hS : ∀ ⦃s⦄, s ∈ S → s⁻¹ ∈ S)
    (hOne : (1 : G) ∉ S) (u v : G) : (mulCayley S).Adj u v ↔ u⁻¹ * v ∈ S := by
  rw [mulCayley_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · simpa using hS h
  · intro h
    refine ⟨fun huv ↦ hOne ?_, Or.inl h⟩
    simpa [huv] using h

/-- **Finite Cayley graphs are vertex-transitive.** Let `G` be a finite group and let `S ⊆ G` be
closed under inverses with `1 ∉ S`. In the Cayley graph `mulCayley S`, distinct vertices `u` and
`v` are adjacent exactly when `u⁻¹ * v ∈ S`. The left translations `L_g : x ↦ g * x`
(`mulCayleyLeftTranslation`) form an injective homomorphism from `G` to the automorphism group
of the graph, and its image acts regularly: for all vertices `u` and `v` there is exactly one
`g` with `L_g u = v`. So the graph is vertex-transitive, and every vertex has degree `|S|`. The
degree is read through any `LocallyFinite` instance of the graph, which every graph on a finite
vertex type has. The set `S` need not generate `G`, and it may be empty.

The page assumes `G` finite. The statement does not need it: the conclusions hold for every
group, the degree conclusion whenever the graph is locally finite, so the finiteness argument
carries a leading underscore.

Source: C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207,
Springer (2001), https://doi.org/10.1007/978-1-4613-0163-9, Chapter 3, which presents Cayley
graphs (§3.7) as a class of vertex-transitive graphs. The other clauses are derived here: the
adjacency in this convention, the injective homomorphism, the regular action and the degree. -/
theorem mulCayley_leftTranslation_regular [_hG : Finite G] (S : Set G)
    (hS : ∀ ⦃s⦄, s ∈ S → s⁻¹ ∈ S) (hOne : (1 : G) ∉ S) [(mulCayley S).LocallyFinite] :
    (∀ u v, (mulCayley S).Adj u v ↔ u ≠ v ∧ u⁻¹ * v ∈ S) ∧
      Function.Injective (mulCayleyLeftTranslation S) ∧
      (∀ u v : G, ∃! g : G, mulCayleyLeftTranslation S g u = v) ∧
      (mulCayley S).IsVertexTransitive ∧
      (mulCayley S).IsRegularOfDegree (Nat.card S) := by
  classical
  have hAdj := adj_iff_inv_mul_mem S hS hOne
  have hRegular (u v : G) : ∃! g : G, mulCayleyLeftTranslation S g u = v := by
    refine ⟨v * u⁻¹, ?_, ?_⟩
    · change (v * u⁻¹) * u = v
      exact inv_mul_cancel_right v u
    · intro g hg
      change g * u = v at hg
      exact (eq_mul_inv_iff_mul_eq).2 hg
  refine ⟨fun u v ↦ ⟨fun h ↦ ⟨h.ne, (hAdj u v).mp h⟩, fun h ↦ (hAdj u v).mpr h.2⟩,
    ?_, hRegular, ?_, ?_⟩
  · intro g h eq
    simpa using congrArg (fun e : mulCayley S ≃g mulCayley S ↦ e (1 : G)) eq
  · intro u v
    obtain ⟨g, hg, _⟩ := hRegular u v
    exact ⟨mulCayleyLeftTranslation S g, hg⟩
  · intro u
    let neighbors : (mulCayley S).neighborSet u ≃ S :=
      { toFun := fun v ↦ ⟨u⁻¹ * v.val, (hAdj u v.val).mp v.property⟩
        invFun := fun s ↦ ⟨u * s.val, (hAdj u (u * s.val)).mpr (by simp [s.property])⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun s ↦ Subtype.ext (by simp) }
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr neighbors

end SimpleGraph
