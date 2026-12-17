/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.LemkeHowson.LabelledEndpoints
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Endpoint partners for a fixed missing label

For each missing label $k$, the completely labelled pairs, including the artificial pair,
are paired by the paths of the configuration graph. This is the combinatorial statement for
an abstract labelled graph pair, not a construction of a bimatrix game's best-response
polytopes or an identification of their completely labelled pairs with Nash equilibria.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.7, pp. 176–178, pairs the equilibria of a nondegenerate
bimatrix game together with the artificial endpoint by fixing a missing label. Here the
pairing is proved for the axiomatized pair of labelled graphs, without constructing the
strategy sets of a game.
-/

namespace MathlibExt.GameTheory.LemkeHowson.LabeledGraphPair

open SimpleGraph

private theorem internal_ncard {V : Type*} {G : SimpleGraph V} {a b x : V}
    {p : G.Walk a b} (hp : p.IsPath) (hx : x ∈ p.support) (ha : x ≠ a) (hb : x ≠ b) :
    (p.toSubgraph.neighborSet x).ncard = 2 := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  apply hp.ncard_neighborSet_toSubgraph_internal_eq_two
  · rintro rfl
    exact ha p.getVert_zero
  · exact lt_of_le_of_ne hi (fun h ↦ hb (h ▸ p.getVert_length))

variable {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
variable (P : LabeledGraphPair K V₁ V₂ m n) (k : K)

/-- **An endpoint path covers its component.** A simple path between two distinct completely
labelled configurations for a fixed missing label $k$ visits exactly the configurations reachable
from its start in the configuration graph.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §§6.6–6.7, pp. 176–177, explain why pivot paths do not branch in
a nondegenerate game and illustrate this with the castle analogy. The equivalence of path
membership and graph reachability for the abstract configurations is proved here. -/
public theorem mem_support_iff_reachable_of_completelyLabeled {a b : P.configurations k}
    (ha : P.IsCompletelyLabeled a.val) (hb : P.IsCompletelyLabeled b.val) (hab : a ≠ b)
    {p : (P.configGraph k).Walk a b} (hp : p.IsPath) (x : P.configurations k) :
    x ∈ p.support ↔ (P.configGraph k).Reachable a x := by
  classical
  let (v : P.configurations k) : Fintype ((P.configGraph k).neighborSet v) :=
    (P.finite_neighborSet_configGraph k v).fintype
  refine ⟨Walk.reachable_of_mem_support p.start_mem_support, fun hx ↦ ?_⟩
  apply p.mem_verts_toSubgraph.mp
  apply hx.mem_subgraphVerts (H := p.toSubgraph) _ (p.mem_verts_toSubgraph.mpr p.start_mem_support)
  intro v hv w hadj
  have heq : p.toSubgraph.neighborSet v = (P.configGraph k).neighborSet v := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset v) _
      (P.finite_neighborSet_configGraph k v)
    rw [SimpleGraph.ncard_neighborSet]
    rcases eq_or_ne v a with rfl | hva
    · rw [(P.degree_configGraph_eq_one_iff k _).2 ha,
        hp.neighborSet_toSubgraph_startpoint (Walk.not_nil_of_ne hab), Set.ncard_singleton]
    rcases eq_or_ne v b with rfl | hvb
    · rw [(P.degree_configGraph_eq_one_iff k _).2 hb,
        hp.neighborSet_toSubgraph_endpoint (Walk.not_nil_of_ne hab), Set.ncard_singleton]
    rw [internal_ncard hp (p.mem_verts_toSubgraph.mp hv) hva hvb]
    exact P.degree_configGraph_le_two k v
  exact heq.ge hadj

/-- **Unique other endpoint.** For a fixed missing label $k$, each completely labelled
configuration has exactly one other completely labelled configuration reachable in its graph.
This includes the artificial configuration.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.7, pp. 176–178, follows a pivot path from any equilibrium of a
nondegenerate game to its partner, which can be the artificial endpoint. Here existence and
uniqueness of the other reachable endpoint are proved under the labelled-graph axioms. -/
public theorem existsUnique_ne_reachable_completelyLabeled (a : P.configurations k)
    (ha : P.IsCompletelyLabeled a.val) :
    ∃! b : P.configurations k,
      b ≠ a ∧ (P.configGraph k).Reachable a b ∧ P.IsCompletelyLabeled b.val := by
  classical
  let : Finite V₁ := Finite.of_injective _ P.left.label_injective
  let : Finite V₂ := Finite.of_injective _ P.right.label_injective
  let : Fintype (P.configurations k) := Fintype.ofFinite _
  -- Changing the distinguished pair leaves the configuration graph unchanged.
  let Q : LabeledGraphPair K V₁ V₂ m n := { P with artificial := a.val, label_artificial := ha }
  obtain ⟨b, hba, hr, hb⟩ : ∃ b : P.configurations k,
      b ≠ a ∧ (P.configGraph k).Reachable a b ∧ P.IsCompletelyLabeled b.val :=
    Q.exists_ne_reachable_completelyLabeled k a rfl
  obtain ⟨p, hp⟩ := hr.exists_isPath
  refine ⟨b, ⟨hba, hr, hb⟩, ?_⟩
  rintro x ⟨hxa, hrx, hx⟩
  by_contra hxb
  have hmem := (P.mem_support_iff_reachable_of_completelyLabeled k ha hb hba.symm hp x).2 hrx
  have hle := Set.ncard_le_ncard (p.toSubgraph.neighborSet_subset x)
  rw [internal_ncard hp hmem hxa hxb, SimpleGraph.ncard_neighborSet,
    (P.degree_configGraph_eq_one_iff k x).2 hx] at hle
  omega

variable (a b : {c // P.IsCompletelyLabeled c})

/-- **Endpoint partner.** For missing label $k$, send a completely labelled pair to the distinct
completely labelled pair on the same configuration path.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.7, p. 178, pairs the endpoints for each missing label in a
nondegenerate game. The function selecting a partner for each completely labelled pair in
the abstract graph is defined here by classical choice. -/
public noncomputable def endpointPartner : {c // P.IsCompletelyLabeled c} :=
  let h := (P.existsUnique_ne_reachable_completelyLabeled k
    ⟨a.val, a.property.mem_configurations k⟩ a.property).exists
  ⟨h.choose.val, h.choose_spec.2.2⟩

/-- **Characterization of partners.** Two completely labelled pairs are partners for $k$ if
and only if they are distinct and joined in the configuration graph for $k$.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.7, pp. 177–178, describes the two ends of each missing-label
path in a nondegenerate game. The characterization of the chosen abstract partner by
inequality and reachability is proved here. -/
public theorem endpointPartner_eq_iff : P.endpointPartner k a = b ↔ b ≠ a ∧
    (P.configGraph k).Reachable ⟨a.val, a.property.mem_configurations k⟩
      ⟨b.val, b.property.mem_configurations k⟩ := by
  let u : P.configurations k := ⟨a.val, a.property.mem_configurations k⟩
  let v : P.configurations k := ⟨b.val, b.property.mem_configurations k⟩
  have h := P.existsUnique_ne_reachable_completelyLabeled k u a.property
  have hs := h.exists.choose_spec
  have huv : v ≠ u ↔ b ≠ a := by simp only [ne_eq, Subtype.ext_iff, v, u]
  change (⟨h.exists.choose.val, hs.2.2⟩ : {c // P.IsCompletelyLabeled c}) = b ↔
    b ≠ a ∧ (P.configGraph k).Reachable u v
  rw [← huv, Subtype.ext_iff]
  change h.exists.choose.val = v.val ↔ _
  rw [← Subtype.ext_iff]
  constructor
  · intro he
    exact he ▸ ⟨hs.1, hs.2.1⟩
  · rintro ⟨hne, hr⟩
    exact h.unique hs ⟨hne, hr, b.property⟩

/-- **Fixed-point-free endpoint involution.** For each missing label $k$, taking the partner
twice returns the original completely labelled pair, and no completely labelled pair is its
own partner.

Source: Bernhard von Stengel, [*Game Theory Basics*](http://www.maths.lse.ac.uk/Personal/stengel/8Sept2016.pdf),
lecture notes of 8 September 2016, §6.7, pp. 177–178, explains that traversing the pivot path in
reverse exchanges its two distinct endpoints in a nondegenerate game. The involution and
absence of fixed points for the abstract partner function are proved here. -/
public theorem endpointPartner_involutive_and_ne : Function.Involutive (P.endpointPartner k) ∧
    ∀ a, P.endpointPartner k a ≠ a := by
  have spec a := (P.endpointPartner_eq_iff k a _).1 rfl
  exact ⟨fun a ↦ (P.endpointPartner_eq_iff k _ a).2 ⟨(spec a).1.symm, (spec a).2.symm⟩,
    fun a ↦ (spec a).1⟩

end MathlibExt.GameTheory.LemkeHowson.LabeledGraphPair
