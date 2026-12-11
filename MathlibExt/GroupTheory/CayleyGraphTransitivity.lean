/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import MathlibExt.Combinatorics.SimpleGraph.VertexTransitive
public import MathlibExt.GroupTheory.CayleyTreeFreeBasis
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The regular action on a Cayley graph -/

@[expose] public section

set_option autoImplicit false

namespace SimpleGraph

variable {G : Type*} [Group G]

/-- Left translation by a group element is an automorphism of the undirected Cayley graph.
Composition of these automorphisms defines a homomorphism from the group. This construction
uses the right-multiplication edge convention; it works without finiteness or a generating set.
See Godsil and Royle, *Algebraic Graph Theory* (2001), Lemma 3.7.1. -/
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
  rw [← MetaMathlibExt.fromRel_directedCayleyGraph_adj_eq_mulCayley, fromRel_adj]
  change (u ≠ v ∧ ((∃ s ∈ S, u * s = v) ∨ ∃ s ∈ S, v * s = u)) ↔ u⁻¹ * v ∈ S
  constructor
  · rintro ⟨_, ⟨s, hs, h⟩ | ⟨s, hs, h⟩⟩
    · subst v
      simpa using hs
    · subst u
      simpa [mul_inv_rev, mul_assoc] using hS hs
  · intro h
    refine ⟨fun huv ↦ hOne ?_, Or.inl ⟨u⁻¹ * v, h, mul_inv_cancel_left u v⟩⟩
    simpa [huv] using h

/-- For a finite group and an inverse-closed connection set `S` not containing the identity,
the Cayley graph has adjacency `u ≠ v` and `u⁻¹ * v ∈ S`. The left translations give an
injective homomorphism into its automorphism group. Their action is regular: for each ordered
pair of vertices there is a unique translating element. The graph is vertex-transitive and
has degree `|S|` at every vertex. No assumption that `S` generates the group is needed, and the
result includes the empty connection set.

Source: C. Godsil and G. Royle, *Algebraic Graph Theory* (2001), Lemma 3.7.1, for the regular
subgroup of automorphisms; see https://doi.org/10.1007/978-1-4613-0163-9. The exact degree is
derived here by counting the neighbors from the connection set. -/
theorem mulCayley_leftTranslation_regular [Finite G] (S : Set G)
    (hS : ∀ ⦃s⦄, s ∈ S → s⁻¹ ∈ S) (hOne : (1 : G) ∉ S) :
    (∀ u v, (mulCayley S).Adj u v ↔ u ≠ v ∧ u⁻¹ * v ∈ S) ∧
      Function.Injective (mulCayleyLeftTranslation S) ∧
      (∀ u v : G, ∃! g : G, mulCayleyLeftTranslation S g • u = v) ∧
      (mulCayley S).IsVertexTransitive ∧
      @IsRegularOfDegree G (mulCayley S) (fun _ ↦ Fintype.ofFinite _) (Nat.card S) := by
  classical
  have hAdj := adj_iff_inv_mul_mem S hS hOne
  have hRegular (u v : G) : ∃! g : G, mulCayleyLeftTranslation S g • u = v := by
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
    let : Fintype ((mulCayley S).neighborSet u) := Fintype.ofFinite _
    let neighbors : (mulCayley S).neighborSet u ≃ S :=
      { toFun := fun v ↦ ⟨u⁻¹ * v.val, (hAdj u v.val).mp v.property⟩
        invFun := fun s ↦ ⟨u * s.val, (hAdj u (u * s.val)).mpr (by simp [s.property])⟩
        left_inv := fun v ↦ Subtype.ext (by simp)
        right_inv := fun s ↦ Subtype.ext (by simp) }
    rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr neighbors

end SimpleGraph
