/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The lazy switch chain on labelled degree realizations

The states are Mathlib `SimpleGraph`s with specified vertex degrees. A proposal chooses four
vertices and an ordered pair of different perfect matchings on them. We encode a matching by
its mate function, a fixed-point-free involution. `Finset.powersetCard` counts the vertex sets,
graph difference and union implement the switch, and `PMF.ofFintype` gives the reference law.

[Public comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SwitchChain.lean#L11-L94)
-/

@[expose] public section

namespace MathlibExt.Probability.LazySwitchChain

open Finset
open scoped BigOperators ENNReal

variable {V A B : Type*}

/-- A perfect matching of a vertex type, represented by the function sending each vertex
 to its mate. -/
abbrev Matching (A : Type*) := {f : A → A // Function.Involutive f ∧ ∀ u, f u ≠ u}

instance [Fintype A] [DecidableEq A] : Fintype (Matching A) := by
  letI : DecidablePred (fun f : A → A ↦ Function.Involutive f ∧ ∀ u, f u ≠ u) :=
    fun f ↦ inferInstanceAs (Decidable ((∀ u, f (f u) = u) ∧ ∀ u, f u ≠ u))
  exact Subtype.fintype _

private def Matching.congr (e : A ≃ B) : Matching A ≃ Matching B where
  toFun m := ⟨fun b ↦ e (m.val (e.symm b)),
    fun b ↦ by simp [m.property.1 (e.symm b)],
    fun b h ↦ m.property.2 (e.symm b) (e.injective (h.trans (e.apply_symm_apply b).symm))⟩
  invFun m := ⟨fun a ↦ e.symm (m.val (e a)),
    fun a ↦ by simp [m.property.1 (e a)],
    fun a h ↦ m.property.2 (e a) (e.symm.injective (h.trans (e.symm_apply_apply a).symm))⟩
  left_inv m := Subtype.ext (funext fun a ↦ by simp)
  right_inv m := Subtype.ext (funext fun b ↦ by simp)

private theorem card_matching_fin_four : Fintype.card (Matching (Fin 4)) = 3 := by
  decide

noncomputable section

/-- The graph of the mate function, with an undirected edge from each vertex to its mate. -/
def Matching.graph (m : Matching A) : SimpleGraph A where
  Adj u v := m.val u = v
  symm := ⟨fun {_ _} h ↦ h ▸ m.property.1 _⟩
  loopless := ⟨m.property.2⟩

/-- The matching as a graph on the ambient vertex type, with no edges outside `s`. -/
def Matching.graphOn {s : Finset V} (m : Matching s) : SimpleGraph V :=
  m.graph.map (Function.Embedding.subtype (· ∈ s))

lemma Matching.graphOn_adj_iff {s : Finset V} (m : Matching s) (u v : V) :
    m.graphOn.Adj u v ↔ ∃ h : u ∈ s, (m.val ⟨u, h⟩ : V) = v := by
  rw [Matching.graphOn, SimpleGraph.map_adj]
  constructor
  · rintro ⟨⟨a, ha⟩, b, hab, rfl, hb⟩
    exact ⟨ha, congrArg Subtype.val hab |>.trans hb⟩
  · rintro ⟨hu, hv⟩
    exact ⟨⟨u, hu⟩, m.val ⟨u, hu⟩, rfl, rfl, hv⟩

open Classical in
/-- A matching contributes one incident edge on its vertex set and none elsewhere. -/
lemma Matching.graphOn_degree [Fintype V] {s : Finset V} (m : Matching s) (u : V) :
    m.graphOn.degree u = if u ∈ s then 1 else 0 := by
  by_cases hu : u ∈ s
  · rw [ite_eq_left hu, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    exact ⟨m.val ⟨u, hu⟩, (m.graphOn_adj_iff _ _).2 ⟨hu, rfl⟩, fun v hv ↦ by
      obtain ⟨_, hv⟩ := (m.graphOn_adj_iff _ _).1 hv
      exact hv.symm⟩
  · rw [ite_eq_right hu, SimpleGraph.degree_eq_zero]
    intro v hv
    exact hu ((m.graphOn_adj_iff _ _).1 hv).choose

open Classical in
/-- The mate-function encoding gives exactly the simple graphs that have degree one on `s`
 and degree zero off `s`. -/
def Matching.equivGraphsOn [Fintype V] (s : Finset V) :
    Matching s ≃ {G : SimpleGraph V // ∀ u, G.degree u = if u ∈ s then 1 else 0} :=
  Equiv.ofBijective (fun m ↦ ⟨m.graphOn, m.graphOn_degree⟩) (by
    constructor
    · intro a b h
      have hG : a.graphOn = b.graphOn := congrArg Subtype.val h
      apply Subtype.ext
      funext u
      apply Subtype.ext
      have ha : a.graphOn.Adj u (a.val u) := (a.graphOn_adj_iff _ _).2 ⟨u.property, rfl⟩
      rw [hG] at ha
      obtain ⟨_, hb⟩ := (b.graphOn_adj_iff _ _).1 ha
      exact hb.symm
    · intro ⟨G, hG⟩
      have mem_of_adj {u v : V} (h : G.Adj u v) : u ∈ s := by
        by_contra hn
        have hzero : G.degree u = 0 := (hG u).trans (ite_eq_right hn)
        exact (Nat.ne_of_gt h.degree_pos_left) hzero
      have unique (u : s) : ∃! v : V, G.Adj u v :=
        SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ((hG u).trans (ite_eq_left u.property))
      let f (u : s) : s := ⟨(unique u).choose, mem_of_adj (unique u).choose_spec.1.symm⟩
      have adj (u : s) : G.Adj u (f u) := (unique u).choose_spec.1
      let m : Matching s := ⟨f,
        fun u ↦ Subtype.ext ((unique (f u)).choose_spec.2 _ (adj u).symm).symm,
        fun u h ↦ G.irrefl (h ▸ adj u)⟩
      refine ⟨m, Subtype.ext (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ?_))⟩
      change m.graphOn.Adj u v ↔ G.Adj u v
      rw [m.graphOn_adj_iff]
      constructor
      · rintro ⟨hu, hv⟩
        exact hv ▸ adj ⟨u, hu⟩
      · intro h
        exact ⟨mem_of_adj h, ((unique ⟨u, mem_of_adj h⟩).choose_spec.2 v h).symm⟩)

/-- Four-element vertex sets, without any ordering of the vertices. -/
abbrev FourSet (V : Type*) := {s : Finset V // s.card = 4}

/-- A proposal selects a four-set and two distinct perfect matchings in order:
 the first is deleted, and the second inserted. -/
def Proposal (V : Type*) :=
  Σ s : FourSet V, {p : Matching s.val × Matching s.val // p.1 ≠ p.2}

open Classical in
instance [Fintype V] : Fintype (Proposal V) := by
  unfold Proposal
  infer_instance

open Classical in
/-- There are exactly six ordered pairs of distinct matchings on a fixed four-set. -/
theorem card_matching_pairs (s : FourSet V) :
    Fintype.card {p : Matching s.val × Matching s.val // p.1 ≠ p.2} = 6 := by
  have h : Fintype.card (Matching s.val) = 3 :=
    (Fintype.card_congr (Matching.congr (s.val.equivFinOfCardEq s.property))).trans
      card_matching_fin_four
  rw [Fintype.card_subtype]
  have heq : (univ.filter fun p : Matching s.val × Matching s.val ↦ p.1 ≠ p.2) =
      (univ : Finset (Matching s.val)).offDiag := by
    ext p
    simp [Finset.mem_offDiag]
  rw [heq, Finset.offDiag_card, Finset.card_univ, h]

/-- The exact proposal space has six choices per unordered four-set. -/
theorem card_proposal [Fintype V] : Fintype.card (Proposal V) = 6 * (Fintype.card V).choose 4 := by
  classical
  have h : Fintype.card (FourSet V) = (Fintype.card V).choose 4 := by
    let e : FourSet V ≃ (univ : Finset V).powersetCard 4 :=
      Equiv.subtypeEquivRight fun s ↦ by simp [Finset.mem_powersetCard]
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]
  unfold Proposal
  rw [Fintype.card_sigma]
  simp only [card_matching_pairs, Finset.sum_const, Finset.card_univ, h, Nat.nsmul_eq_mul,
    Nat.mul_comm]

/-- The first matching's edges, which a valid proposal deletes. -/
def Proposal.deleted (p : Proposal V) : SimpleGraph V := p.2.val.1.graphOn

/-- The second matching's edges, which a valid proposal inserts. -/
def Proposal.inserted (p : Proposal V) : SimpleGraph V := p.2.val.2.graphOn

/-- A switch is valid exactly if every edge to delete is present and every edge to insert
 is absent. -/
def Proposal.Valid (p : Proposal V) (G : SimpleGraph V) : Prop :=
  p.deleted ≤ G ∧ Disjoint p.inserted G

open Classical in
/-- Execute the edge replacement on a valid proposal, and hold on an invalid proposal. -/
def Proposal.apply (p : Proposal V) (G : SimpleGraph V) : SimpleGraph V :=
  if p.Valid G then (G \ p.deleted) ⊔ p.inserted else G

lemma Proposal.apply_of_valid (p : Proposal V) {G : SimpleGraph V} (h : p.Valid G) :
    p.apply G = (G \ p.deleted) ⊔ p.inserted := ite_eq_left h

lemma Proposal.apply_of_not_valid (p : Proposal V) {G : SimpleGraph V} (h : ¬ p.Valid G) :
    p.apply G = G := ite_eq_right h

open Classical in
/-- A valid switch removes and inserts the same number of incident edges at every vertex.
 An invalid proposal holds, so it also preserves degrees. -/
theorem Proposal.degree_apply [Fintype V] (p : Proposal V) (G : SimpleGraph V) (v : V) :
    (p.apply G).degree v = G.degree v := by
  by_cases h : p.Valid G
  · have hd : p.deleted.degree v = p.inserted.degree v := by
      unfold Proposal.deleted Proposal.inserted
      rw [Matching.graphOn_degree, Matching.graphOn_degree]
    have hs : p.deleted.neighborFinset v ⊆ G.neighborFinset v := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact h.1 hw
    have hi : Disjoint (G \ p.deleted) p.inserted := h.2.symm.mono_left sdiff_le
    have hn := SimpleGraph.disjoint_neighborFinset_of_disjoint _ _ v hi
    rw [p.apply_of_valid h, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_sup, Finset.card_union_of_disjoint hn,
      SimpleGraph.neighborFinset_sdiff, SimpleGraph.card_neighborFinset_eq_degree p.inserted v,
      ← hd, ← SimpleGraph.card_neighborFinset_eq_degree p.deleted v,
      Finset.card_sdiff_add_card_eq_card hs, SimpleGraph.card_neighborFinset_eq_degree]
  · rw [p.apply_of_not_valid h]

open Classical in
/-- The labelled realizations of a prescribed degree sequence. -/
def Realization [Fintype V] (d : V → ℕ) := {G : SimpleGraph V // ∀ v, G.degree v = d v}

instance [Fintype V] (d : V → ℕ) : Fintype (Realization d) := by
  classical
  unfold Realization
  letI : Fintype (SimpleGraph V) := Fintype.ofFinite _
  infer_instance

/-- Apply a proposal as a map on realizations of the same degree sequence. -/
def Proposal.step [Fintype V] {d : V → ℕ} (p : Proposal V) (G : Realization d) : Realization d :=
  ⟨p.apply G.val, fun v ↦ (p.degree_apply G.val v).trans (G.property v)⟩

variable [Fintype V] {d : V → ℕ}

open Classical in
/-- Count all proposals taking `G` to `H`, including invalid proposals when `H = G`. -/
def proposalCount (G H : Realization d) : ℕ := (univ.filter fun p : Proposal V ↦ p.step G = H).card

private lemma sum_proposalCount (G : Realization d) :
    (∑ H : Realization d, proposalCount G H) = Fintype.card (Proposal V) := by
  classical
  simpa only [proposalCount, Finset.mem_univ, Finset.filter_true, Finset.card_univ] using
    Finset.sum_card_fiberwise_eq_card_filter univ univ (fun p : Proposal V ↦ p.step G)

open Classical in
/-- An entry of the lazy switch chain: one half of the identity plus the proposal count
 divided by `12 * (n.choose 4)`, where `n` is the number of vertices. If `n < 4`, division
 by zero makes the proposal term zero; the entry formula is not a probability kernel then. -/
def kernel (G H : Realization d) : ℝ :=
  (if G = H then 1 / 2 else 0) + proposalCount G H / (12 * ((Fintype.card V).choose 4 : ℝ))

/-- All entries of the formula are nonnegative, including below four vertices. -/
lemma kernel_nonneg (G H : Realization d) : 0 ≤ kernel G H := by
  unfold kernel
  apply add_nonneg _ (by positivity)
  split <;> positivity

open Classical in
/-- With at least four vertices there is a nonempty proposal space, so the second term
 is half the probability of reaching `H` by a uniform draw from that space. -/
theorem kernel_eq_half_uniform (hn : 4 ≤ Fintype.card V) (G H : Realization d) :
    Nonempty (Proposal V) ∧
    kernel G H = (if G = H then (1 : ℝ) / 2 else 0) +
      1 / 2 * ((proposalCount G H : ℝ) / Fintype.card (Proposal V)) := by
  constructor
  · apply Fintype.card_pos_iff.mp
    rw [card_proposal]
    exact Nat.mul_pos (by decide) (Nat.choose_pos hn)
  · rw [kernel, card_proposal, Nat.cast_mul, Nat.cast_ofNat, one_div_mul_eq_div, div_div]
    congr 2
    ring

/-- For at least four vertices the lazy switch chain has stochastic rows. -/
theorem sum_kernel (hn : 4 ≤ Fintype.card V) (G : Realization d) :
    (∑ H : Realization d, kernel G H) = 1 := by
  classical
  have hne : (Fintype.card (Proposal V) : ℝ) ≠ 0 := by
    let : Nonempty (Proposal V) := (kernel_eq_half_uniform hn G G).1
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Proposal V) ≠ 0)
  have hc : (∑ H : Realization d, (proposalCount G H : ℝ)) = Fintype.card (Proposal V) := by
    exact_mod_cast sum_proposalCount G
  calc
    _ = ∑ H : Realization d, ((if G = H then (1 : ℝ) / 2 else 0) +
        1 / 2 * ((proposalCount G H : ℝ) / Fintype.card (Proposal V))) :=
      Finset.sum_congr rfl fun H _ ↦ (kernel_eq_half_uniform hn G H).2
    _ = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, hc, div_self hne, mul_one]
      have hdiag : (∑ H : Realization d, if G = H then (1 : ℝ) / 2 else 0) = 1 / 2 := by simp
      rw [hdiag]
      norm_num

open Classical in
/-- Below four vertices only the half-weight diagonal term survives. -/
theorem kernel_of_lt_four (hn : Fintype.card V < 4) (G H : Realization d) :
    kernel G H = if G = H then (1 : ℝ) / 2 else 0 := by
  simp [kernel, Nat.choose_eq_zero_of_lt hn]

/-- Below four vertices any existing row has mass one half, not one. -/
theorem sum_kernel_of_lt_four (hn : Fintype.card V < 4) (G : Realization d) :
    (∑ H : Realization d, kernel G H) = 1 / 2 := by
  classical
  simp [kernel_of_lt_four hn]

/-- The uniform reference law on a nonempty type of labelled realizations. -/
def uniformReference (d : V → ℕ) [Nonempty (Realization d)] : PMF (Realization d) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Realization d) : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast
      (Fintype.card_ne_zero : Fintype.card (Realization d) ≠ 0)) (ENNReal.natCast_ne_top _))

/-- The uniform law gives every realization the reciprocal of the number of realizations. -/
@[simp] lemma uniformReference_apply [Nonempty (Realization d)] (G : Realization d) :
    uniformReference d G = (Fintype.card (Realization d) : ℝ≥0∞)⁻¹ := rfl

end

end MathlibExt.Probability.LazySwitchChain
