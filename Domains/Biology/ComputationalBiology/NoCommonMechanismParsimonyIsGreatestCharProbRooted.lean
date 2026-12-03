/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-!
# Maximum character probability on rooted phylogenetic trees

This module defines rooted phylogenetic trees and the single-character fully symmetric r-state
model: character length, the parameter box, and extension and character probabilities. It proves
Theorem 1 for rooted trees: for `r ≥ 2` states, the maximum character probability over
`0 ≤ p e ≤ (r - 1) / r` is attained and equals `r ^ (-(l(χ, T) + 1))`. The root may have
degree two or be a labelled leaf. The existing declaration names are kept for compatibility
with the pinned interface.

Sources: C. Tuffley and M. Steel, "Links between maximum likelihood and maximum parsimony under a
simple model of site substitution", Bulletin of Mathematical Biology 59 (1997) 581–607,
doi:10.1007/BF02459467, Definitions 1–2, equations (1)–(3), (13), Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

/-- A **rooted phylogenetic tree** on the taxa `X`: a finite tree with a root vertex, whose
labelled vertices are leaves (distinct taxa getting distinct leaves), whose other leaves can only
be the root, whose unlabelled vertices other than the root have degree at least three, and whose
root, if unlabelled, has degree at least two. The root may be a leaf. -/
structure RootedPhyloTree (X : Type) : Type 1 where
  /-- The vertex type. -/
  V : Type
  /-- The vertex type is finite. -/
  [fintype : Fintype V]
  /-- The tree. -/
  G : SimpleGraph V
  /-- Adjacency is decidable (so that degrees are defined). -/
  [decRel : DecidableRel G.Adj]
  /-- `G` is a tree. -/
  isTree : G.IsTree
  /-- The leaf of each taxon. -/
  label : X → V
  /-- The root. -/
  root : V
  /-- Distinct taxa have distinct leaves. -/
  label_injective : Function.Injective label
  /-- Labelled vertices are leaves. -/
  degree_label : ∀ x, G.degree (label x) = 1
  /-- Every unlabelled vertex other than the root has degree at least three. -/
  three_le_degree : ∀ v ∉ Set.range label, v ≠ root → 3 ≤ G.degree v
  /-- An unlabelled root has degree at least two. -/
  two_le_degree_root : root ∉ Set.range label → 2 ≤ G.degree root

attribute [instance] RootedPhyloTree.fintype RootedPhyloTree.decRel

section Model

variable {X S V : Type} [Fintype S] [Fintype V] (G : SimpleGraph V) (ℓ : X → V)

/-- The state function `σ` **extends** the character `χ`: it agrees with `χ` at every leaf. -/
def IsExtension (χ : X → S) (σ : V → S) : Prop :=
  ∀ x, σ (ℓ x) = χ x

/-- The edge `e` **changes** under the state function `σ`: its endpoints get different states. -/
def Changed (σ : V → S) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v => σ u ≠ σ v, fun _ _ => propext ne_comm⟩

open Classical in
/-- The **changing number** `ch(σ)`: the number of edges whose endpoints get different states. -/
noncomputable def changeNumber (σ : V → S) : ℕ :=
  (G.edgeFinset.filter (Changed σ)).card

open Classical in
/-- The **length** `l(χ, T)` of a character: the least changing number of an extension. -/
noncomputable def charLength (χ : X → S) : ℕ :=
  sInf {c | ∃ σ : V → S, IsExtension ℓ χ σ ∧ changeNumber G σ = c}

open Classical in
/-- The parameter vector `p` lies in the closed box: `0 ≤ p e ≤ (r - 1) / r` on every edge. -/
def InBox (p : Sym2 V → ℝ) : Prop :=
  ∀ e ∈ G.edgeSet, 0 ≤ p e ∧ p e ≤ ((Fintype.card S : ℝ) - 1) / Fintype.card S

open Classical in
/-- The probability of the extension `σ` in the fully symmetric model (equation (2)):
`(1 / r) ∏_{e unchanged} (1 - p e) ∏_{e changed} p e / (r - 1)`. -/
noncomputable def extProb (p : Sym2 V → ℝ) (σ : V → S) : ℝ :=
  (Fintype.card S : ℝ)⁻¹ * ∏ e ∈ G.edgeFinset,
    if Changed σ e then p e / ((Fintype.card S : ℝ) - 1) else 1 - p e

open Classical in
/-- The probability of the character `χ` (equation (3)): the sum over its extensions. -/
noncomputable def charProb (p : Sym2 V → ℝ) (χ : X → S) : ℝ :=
  ∑ σ ∈ Finset.univ.filter (IsExtension ℓ χ), extProb G p σ

end Model

private theorem exists_extension {X S V : Type} [Nonempty S]
    (ℓ : X → V) (hℓ : Function.Injective ℓ) (χ : X → S) :
    ∃ σ : V → S, IsExtension ℓ χ σ := by
  classical
  exact ⟨Function.extend ℓ χ (fun _ => Classical.ofNonempty),
    fun x => hℓ.extend_apply χ _ x⟩

private theorem exists_minimizer {X S V : Type} [Fintype V] [Nonempty S]
    (G : SimpleGraph V) (ℓ : X → V) (hℓ : Function.Injective ℓ) (χ : X → S) :
    ∃ σ : V → S, IsExtension ℓ χ σ ∧ changeNumber G σ = charLength G ℓ χ := by
  obtain ⟨σ, hσ⟩ := exists_extension ℓ hℓ χ
  exact csInf_mem (s := {c | ∃ τ : V → S, IsExtension ℓ χ τ ∧ changeNumber G τ = c})
    ⟨changeNumber G σ, σ, hσ, rfl⟩

private theorem charLength_le {X S V : Type} [Fintype V]
    (G : SimpleGraph V) (ℓ : X → V) (χ : X → S) (σ : V → S)
    (hσ : IsExtension ℓ χ σ) : charLength G ℓ χ ≤ changeNumber G σ :=
  csInf_le' ⟨σ, hσ, rfl⟩

private theorem card_pos {S : Type} [Fintype S] (hS : 2 ≤ Fintype.card S) :
    0 < (Fintype.card S : ℝ) := by
  exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hS)

private theorem card_sub_one_pos {S : Type} [Fintype S] (hS : 2 ≤ Fintype.card S) :
    0 < (Fintype.card S : ℝ) - 1 := by
  have hr : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
  linarith

private theorem extProb_nonneg {S V : Type} [Fintype S] [Fintype V]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (p : Sym2 V → ℝ)
    (hp : InBox (S := S) G p) (σ : V → S) : 0 ≤ extProb G p σ := by
  classical
  have hr := card_pos hS
  have hr' := card_sub_one_pos hS
  unfold extProb
  refine mul_nonneg (inv_nonneg.mpr hr.le) (Finset.prod_nonneg ?_)
  intro e he
  have he' := hp e (SimpleGraph.mem_edgeFinset.mp he)
  split_ifs
  · exact div_nonneg he'.1 hr'.le
  · have hle : ((Fintype.card S : ℝ) - 1) / Fintype.card S ≤ 1 := by
      apply (div_le_iff₀ hr).mpr
      linarith
    exact sub_nonneg.mpr (he'.2.trans hle)

open Classical in
private theorem extProb_minimizer_corner {S V : Type} [Fintype S] [Fintype V]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (σ : V → S) :
    extProb G
      (fun e => if Changed σ e then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0) σ =
      (((Fintype.card S : ℝ) ^ (changeNumber G σ + 1))⁻¹) := by
  classical
  have hdiv : (((Fintype.card S : ℝ) - 1) / Fintype.card S) /
      ((Fintype.card S : ℝ) - 1) = (Fintype.card S : ℝ)⁻¹ := by
    field_simp [(card_sub_one_pos hS).ne']
  unfold extProb
  have hfactor : ∀ e : Sym2 V,
      (if Changed σ e then
        (if Changed σ e then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0) /
          ((Fintype.card S : ℝ) - 1)
      else 1 - (if Changed σ e then
        ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0)) =
      if Changed σ e then (Fintype.card S : ℝ)⁻¹ else 1 := by
    intro e
    split_ifs <;> simp_all
  simp only [hfactor, Finset.prod_ite, Finset.prod_const]
  simp [changeNumber, pow_succ, mul_comm]

private theorem exists_probability_ge {X S V : Type} [Fintype S] [Fintype V]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (ℓ : X → V)
    (hℓ : Function.Injective ℓ) (χ : X → S) :
    ∃ p, InBox (S := S) G p ∧
      (((Fintype.card S : ℝ) ^ (charLength G ℓ χ + 1))⁻¹) ≤ charProb G ℓ p χ := by
  classical
  let : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨σ, hσ, hmin⟩ := exists_minimizer G ℓ hℓ χ
  let p : Sym2 V → ℝ := fun e =>
    if Changed σ e then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0
  have hp : InBox (S := S) G p := by
    intro e _
    have hnonneg := div_nonneg (card_sub_one_pos hS).le (card_pos hS).le
    dsimp [p]
    split_ifs <;> simp_all
  refine ⟨p, hp, ?_⟩
  rw [← hmin, ← extProb_minimizer_corner hS G σ]
  exact Finset.single_le_sum (fun τ _ => extProb_nonneg hS G p hp τ)
    (by simp [hσ])

private theorem rooted_taxa_nonempty {X : Type} (T : RootedPhyloTree X) : Nonempty X := by
  classical
  by_contra hX
  have hrange : ∀ v, v ∉ Set.range T.label := by
    rintro v ⟨x, _⟩
    exact hX ⟨x⟩
  have hdegree : ∀ v, 2 ≤ T.G.degree v := by
    intro v
    by_cases hv : v = T.root
    · subst v
      exact T.two_le_degree_root (hrange T.root)
    · exact le_trans (by decide) (T.three_le_degree v (hrange v) hv)
  have hsum : (∑ v : T.V, 2) ≤ ∑ v : T.V, T.G.degree v :=
    Finset.sum_le_sum (fun v _ => hdegree v)
  have ht := T.isTree.card_edgeFinset
  have hd := T.G.sum_degrees_eq_twice_card_edges
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega
private def flatGraph {S V : Type} (G : SimpleGraph V) (σ : V → S) : SimpleGraph V :=
  G.deleteEdges {e | Changed σ e}

private theorem flatGraph_adj {S V : Type} (G : SimpleGraph V) (σ : V → S) (u v : V) :
    (flatGraph G σ).Adj u v ↔ G.Adj u v ∧ σ u = σ v := by
  simp [flatGraph, Changed]

private theorem state_eq_of_reachable {S V : Type} (G : SimpleGraph V) (σ : V → S)
    {u v : V} (h : (flatGraph G σ).Reachable u v) : σ u = σ v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (flatGraph_adj G σ _ _ |>.mp h).2.trans ih

open Classical in
private theorem delete_component_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (A : Finset (Sym2 V)) (hA : A ⊆ G.edgeFinset) :
    Nat.card (G.deleteEdges A).ConnectedComponent = A.card + 1 := by
  classical
  have hc := (hG.isAcyclic.anti (G.deleteEdges_le A)).ncard_edgeSet_add_card_connectedComponent
  have ht := hG.card_edgeFinset
  rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.edgeFinset,
    SimpleGraph.edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hA,
    Nat.card_eq_fintype_card (α := V)] at hc
  have hle := Finset.card_le_card hA
  omega

private theorem flat_component_card {S V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsTree) (σ : V → S) :
    Nat.card (flatGraph G σ).ConnectedComponent = changeNumber G σ + 1 := by
  classical
  have hflat : flatGraph G σ = G.deleteEdges (G.edgeFinset.filter (Changed σ)) := by
    ext u v
    rw [flatGraph_adj]
    constructor
    · rintro ⟨hadj, heq⟩
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hadj, fun hmem => ?_⟩
      exact (Finset.mem_filter.mp hmem).2 heq
    · intro h
      obtain ⟨hadj, hn⟩ := SimpleGraph.deleteEdges_adj.mp h
      refine ⟨hadj, ?_⟩
      by_contra hne
      exact hn (Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, hne⟩)
  rw [hflat]
  exact delete_component_card G hG _ (Finset.filter_subset _ _)

private theorem exists_min_change {S V : Type} [Fintype V] (G : SimpleGraph V)
    (P : (V → S) → Prop) (hP : ∃ σ, P σ) :
    ∃ σ, P σ ∧ ∀ τ, P τ → changeNumber G σ ≤ changeNumber G τ := by
  obtain ⟨σ₀, hσ₀⟩ := hP
  let C : Set ℕ := {c | ∃ σ, P σ ∧ changeNumber G σ = c}
  obtain ⟨σ, hσ, hmin⟩ := csInf_mem (s := C) ⟨changeNumber G σ₀, σ₀, hσ₀, rfl⟩
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  rw [hmin]
  exact csInf_le' (s := C) ⟨τ, hτ, rfl⟩

private theorem minimal_component_labelled {X S V : Type} [Fintype V] [Nonempty X]
    (G : SimpleGraph V) (hG : G.Connected) (ℓ : X → V) (χ : X → S)
    (H : SimpleGraph V) (σ : V → S) (hσ : IsExtension ℓ χ σ)
    (hH : H ≤ flatGraph G σ)
    (hmin : ∀ τ, IsExtension ℓ χ τ → H ≤ flatGraph G τ →
      changeNumber G σ ≤ changeNumber G τ)
    (c : (flatGraph G σ).ConnectedComponent) :
    ∃ x, (flatGraph G σ).connectedComponentMk (ℓ x) = c := by
  classical
  by_contra hc
  have hlabel : ∀ x, (flatGraph G σ).connectedComponentMk (ℓ x) ≠ c := by
    simpa using hc
  obtain ⟨v, hv⟩ := c.exists_rep
  obtain ⟨p⟩ := hG v (ℓ (Classical.ofNonempty : X))
  obtain ⟨d, _, hu, hw⟩ := p.exists_boundary_dart c.supp hv
    (hlabel (Classical.ofNonempty : X))
  let τ : V → S := fun z =>
    if (flatGraph G σ).connectedComponentMk z = c then σ d.snd else σ z
  have heq : ∀ u v, (flatGraph G σ).Adj u v → τ u = τ v := by
    intro u v huv
    have hcomp := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv
    have hs := (flatGraph_adj G σ u v).mp huv |>.2
    dsimp [τ]
    rw [hcomp]
    split_ifs <;> simp_all
  have hτ : IsExtension ℓ χ τ := by
    intro x
    simpa [τ, hlabel x] using hσ x
  have hHτ : H ≤ flatGraph G τ := by
    intro u v huv
    exact (flatGraph_adj G τ u v).mpr
      ⟨((flatGraph_adj G σ u v).mp (hH huv)).1, heq u v (hH huv)⟩
  have hsub : G.edgeFinset.filter (Changed τ) ⊆ G.edgeFinset.filter (Changed σ) := by
    intro e he
    obtain ⟨he, hchanged⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      change σ u ≠ σ v
      intro huv
      exact hchanged (heq u v ((flatGraph_adj G σ u v).mpr
        ⟨SimpleGraph.mem_edgeFinset.mp he, huv⟩))
  have hremove : s(d.fst, d.snd) ∈ G.edgeFinset.filter (Changed σ) := by
    refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr d.adj, ?_⟩
    change σ d.fst ≠ σ d.snd
    intro he
    exact hw ((c.mem_supp_congr_adj ((flatGraph_adj G σ _ _).mpr ⟨d.adj, he⟩)).mp hu)
  have hnot : s(d.fst, d.snd) ∉ G.edgeFinset.filter (Changed τ) := by
    intro he
    have hchange : τ d.fst ≠ τ d.snd := (Finset.mem_filter.mp he).2
    apply hchange
    dsimp only [τ]
    have hu' : (flatGraph G σ).connectedComponentMk d.fst = c := hu
    simp only [ite_eq_left hu', ite_self]
  have hlt : changeNumber G τ < changeNumber G σ := by
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hnot (he.symm ▸ hremove)⟩
  exact hlt.not_ge (hmin τ hτ hHτ)
private theorem compatible_card_le {X S V : Type} [Fintype S] [Finite V]
    (G H : SimpleGraph V) (ℓ : X → V) (χ : X → S) :
    Nat.card {σ : V → S // IsExtension ℓ χ σ ∧ H ≤ flatGraph G σ} ≤
      Fintype.card S ^ (Nat.card H.ConnectedComponent -
        Nat.card {c : H.ConnectedComponent // ∃ x, H.connectedComponentMk (ℓ x) = c}) := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let L : H.ConnectedComponent → Prop := fun c => ∃ x, H.connectedComponentMk (ℓ x) = c
  let rep : H.ConnectedComponent → V := fun c => c.exists_rep.choose
  have hrep : ∀ c, H.connectedComponentMk (rep c) = c := fun c => c.exists_rep.choose_spec
  let f : {σ : V → S // IsExtension ℓ χ σ ∧ H ≤ flatGraph G σ} →
      ({c : H.ConnectedComponent // ¬L c} → S) := fun σ c => σ.1 (rep c.1)
  have hinj : Function.Injective f := by
    intro σ τ h
    apply Subtype.ext
    funext v
    by_cases hv : L (H.connectedComponentMk v)
    · obtain ⟨x, hx⟩ := hv
      have hreach : H.Reachable v (ℓ x) := SimpleGraph.ConnectedComponent.exact hx.symm
      exact (state_eq_of_reachable G σ.1 (hreach.mono σ.2.2)).trans
        ((σ.2.1 x).trans ((τ.2.1 x).symm.trans
          (state_eq_of_reachable G τ.1 (hreach.mono τ.2.2)).symm))
    · let c : {c : H.ConnectedComponent // ¬L c} := ⟨H.connectedComponentMk v, hv⟩
      have hreach : H.Reachable v (rep c.1) :=
        SimpleGraph.ConnectedComponent.exact (hrep c.1).symm
      exact (state_eq_of_reachable G σ.1 (hreach.mono σ.2.2)).trans
        ((congrFun h c).trans (state_eq_of_reachable G τ.1 (hreach.mono τ.2.2)).symm)
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fun, Fintype.card_subtype_compl] at hcard
  simpa only [Nat.card_eq_fintype_card] using hcard

private theorem labelled_component_card_ge {X S V : Type} [Fintype V] [Nonempty X]
    (G : SimpleGraph V) (hG : G.IsTree) (H : SimpleGraph V) (ℓ : X → V) (χ : X → S)
    (hP : ∃ σ : V → S, IsExtension ℓ χ σ ∧ H ≤ flatGraph G σ) :
    charLength G ℓ χ + 1 ≤
      Nat.card {c : H.ConnectedComponent // ∃ x, H.connectedComponentMk (ℓ x) = c} := by
  classical
  obtain ⟨σ, ⟨hσ, hH⟩, hmin⟩ := exists_min_change G
    (fun σ => IsExtension ℓ χ σ ∧ H ≤ flatGraph G σ) hP
  have hc := minimal_component_labelled G hG.connected ℓ χ H σ hσ hH
    (fun τ hτ hHτ => hmin τ ⟨hτ, hHτ⟩)
  let x : (flatGraph G σ).ConnectedComponent → X := fun c => (hc c).choose
  have hx : ∀ c, (flatGraph G σ).connectedComponentMk (ℓ (x c)) = c :=
    fun c => (hc c).choose_spec
  let f : (flatGraph G σ).ConnectedComponent →
      {c : H.ConnectedComponent // ∃ x, H.connectedComponentMk (ℓ x) = c} :=
    fun c => ⟨H.connectedComponentMk (ℓ (x c)), x c, rfl⟩
  have hinj : Function.Injective f := by
    intro c d h
    have he : H.connectedComponentMk (ℓ (x c)) = H.connectedComponentMk (ℓ (x d)) :=
      congrArg Subtype.val h
    have he' := SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.ConnectedComponent.exact he |>.mono hH)
    simpa only [hx] using he'
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [flat_component_card G hG σ] at hcard
  exact le_trans (Nat.add_le_add_right (charLength_le G ℓ χ σ hσ) 1) hcard

open Classical in
private theorem corner_extProb {S V : Type} [Fintype S] [Fintype V]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (A : Finset (Sym2 V))
    (hA : A ⊆ G.edgeFinset) (σ : V → S) :
    extProb G
      (fun e => if e ∈ A then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0) σ =
      if G.deleteEdges A ≤ flatGraph G σ then
        (((Fintype.card S : ℝ) ^ (A.card + 1))⁻¹) else 0 := by
  classical
  have hr := (card_pos hS).ne'
  have hr' := (card_sub_one_pos hS).ne'
  have hdiv : (((Fintype.card S : ℝ) - 1) / Fintype.card S) /
      ((Fintype.card S : ℝ) - 1) = (Fintype.card S : ℝ)⁻¹ := by
    field_simp
  have hsub : 1 - ((Fintype.card S : ℝ) - 1) / Fintype.card S =
      (Fintype.card S : ℝ)⁻¹ := by
    field_simp
    ring
  split_ifs with hH
  · have hfactor : ∀ e ∈ G.edgeFinset,
        (if Changed σ e then
          (if e ∈ A then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0) /
            ((Fintype.card S : ℝ) - 1)
        else 1 - (if e ∈ A then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0)) =
        if e ∈ A then (Fintype.card S : ℝ)⁻¹ else 1 := by
      intro e he
      by_cases heA : e ∈ A
      · split_ifs <;> simp_all
      · have hunchanged : ¬Changed σ e := by
          induction e using Sym2.inductionOn with
          | _ u v =>
            exact not_not.mpr ((flatGraph_adj G σ u v).mp
              (hH (SimpleGraph.deleteEdges_adj.mpr
                ⟨SimpleGraph.mem_edgeFinset.mp he, heA⟩))).2
        simp [heA, hunchanged]
    unfold extProb
    rw [Finset.prod_congr rfl hfactor]
    have hfilter : G.edgeFinset.filter (fun e => e ∈ A) = A := by
      ext e
      exact ⟨fun he => (Finset.mem_filter.mp he).2,
        fun he => Finset.mem_filter.mpr ⟨hA he, he⟩⟩
    simp only [Finset.prod_ite, Finset.prod_const, hfilter]
    simp [pow_succ, mul_comm]
  · have hfail : ∃ u v, (G.deleteEdges A).Adj u v ∧ σ u ≠ σ v := by
      by_contra hn
      apply hH
      intro u v huv
      apply (flatGraph_adj G σ u v).mpr
      refine ⟨G.deleteEdges_le A huv, ?_⟩
      by_contra hne
      exact hn ⟨u, v, huv, hne⟩
    obtain ⟨u, v, huv, hne⟩ := hfail
    obtain ⟨huv, heA⟩ := SimpleGraph.deleteEdges_adj.mp huv
    unfold extProb
    apply mul_eq_zero_of_right
    have he : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    apply Finset.prod_eq_zero he
    have hchanged : Changed σ s(u, v) := hne
    have heA' : s(u, v) ∉ A := heA
    simp [hchanged, heA']
open Classical in
private theorem corner_charProb {X S V : Type} [Fintype S] [Fintype V]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (ℓ : X → V) (χ : X → S)
    (A : Finset (Sym2 V)) (hA : A ⊆ G.edgeFinset) :
    charProb G ℓ
      (fun e => if e ∈ A then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0) χ =
      (Nat.card {σ : V → S // IsExtension ℓ χ σ ∧ G.deleteEdges A ≤ flatGraph G σ} : ℝ) *
        (((Fintype.card S : ℝ) ^ (A.card + 1))⁻¹) := by
  classical
  unfold charProb
  simp only [corner_extProb hS G A hA]
  rw [← Finset.sum_filter, Finset.filter_filter]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

open Classical in
private theorem corner_upper {X S V : Type} [Fintype S] [Fintype V] [Nonempty X]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (hG : G.IsTree) (ℓ : X → V) (χ : X → S)
    (A : Finset (Sym2 V)) (hA : A ⊆ G.edgeFinset) :
    charProb G ℓ
      (fun e => if e ∈ A then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0) χ ≤
      (((Fintype.card S : ℝ) ^ (charLength G ℓ χ + 1))⁻¹) := by
  classical
  rw [corner_charProb hS G ℓ χ A hA]
  let H := G.deleteEdges A
  let N := Nat.card {σ : V → S // IsExtension ℓ χ σ ∧ H ≤ flatGraph G σ}
  by_cases hP : ∃ σ : V → S, IsExtension ℓ χ σ ∧ H ≤ flatGraph G σ
  · let c := Nat.card H.ConnectedComponent
    let b := Nat.card {c : H.ConnectedComponent // ∃ x, H.connectedComponentMk (ℓ x) = c}
    have hN : N ≤ Fintype.card S ^ (c - b) := compatible_card_le G H ℓ χ
    have hb : charLength G ℓ χ + 1 ≤ b := labelled_component_card_ge G hG H ℓ χ hP
    have hc : c = A.card + 1 := delete_component_card G hG A hA
    have hbc : b ≤ c := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hexp : c - b + (charLength G ℓ χ + 1) ≤ A.card + 1 := by omega
    have hNr : (N : ℝ) ≤ (Fintype.card S : ℝ) ^ (c - b) := by exact_mod_cast hN
    have hr := card_pos hS
    have hrone : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast (by omega : 1 ≤ Fintype.card S)
    have hmul : (N : ℝ) * (Fintype.card S : ℝ) ^ (charLength G ℓ χ + 1) ≤
        (Fintype.card S : ℝ) ^ (A.card + 1) := by
      calc
        _ ≤ (Fintype.card S : ℝ) ^ (c - b) *
            (Fintype.card S : ℝ) ^ (charLength G ℓ χ + 1) :=
          mul_le_mul_of_nonneg_right hNr (pow_nonneg hr.le _)
        _ = (Fintype.card S : ℝ) ^ (c - b + (charLength G ℓ χ + 1)) :=
          (pow_add _ _ _).symm
        _ ≤ _ := pow_le_pow_right₀ hrone hexp
    change (N : ℝ) * ((Fintype.card S : ℝ) ^ (A.card + 1))⁻¹ ≤ _
    rw [← div_eq_mul_inv, inv_eq_one_div]
    apply (div_le_div_iff₀ (pow_pos hr _) (pow_pos hr _)).mpr
    simpa only [one_mul] using hmul
  · have hN : N = 0 := by
      let : IsEmpty {σ : V → S // IsExtension ℓ χ σ ∧ H ≤ flatGraph G σ} :=
        ⟨fun σ => hP ⟨σ.1, σ.2⟩⟩
      exact Nat.card_of_isEmpty
    change (N : ℝ) * ((Fintype.card S : ℝ) ^ (A.card + 1))⁻¹ ≤ _
    rw [hN, Nat.cast_zero, zero_mul]
    exact inv_nonneg.mpr (pow_nonneg (card_pos hS).le _)
open Classical in
private theorem extProb_affine {S V : Type} [Fintype S] [Fintype V]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (p : Sym2 V → ℝ) (e : Sym2 V)
    (he : e ∈ G.edgeFinset) (σ : V → S) :
    extProb G p σ =
      (1 - p e / (((Fintype.card S : ℝ) - 1) / Fintype.card S)) *
        extProb G (Function.update p e 0) σ +
      (p e / (((Fintype.card S : ℝ) - 1) / Fintype.card S)) *
        extProb G (Function.update p e (((Fintype.card S : ℝ) - 1) / Fintype.card S)) σ := by
  classical
  have hr := (card_pos hS).ne'
  have hr' := (card_sub_one_pos hS).ne'
  have hprod : ∀ a : ℝ,
      (∏ i ∈ G.edgeFinset.erase e,
        if Changed σ i then Function.update p e a i / ((Fintype.card S : ℝ) - 1)
        else 1 - Function.update p e a i) =
      ∏ i ∈ G.edgeFinset.erase e,
        if Changed σ i then p i / ((Fintype.card S : ℝ) - 1) else 1 - p i := by
    intro a
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  unfold extProb
  repeat rw [← Finset.mul_prod_erase G.edgeFinset _ he]
  rw [hprod 0, hprod (((Fintype.card S : ℝ) - 1) / Fintype.card S)]
  simp only [Function.update_self]
  split_ifs <;> field_simp <;> ring

open Classical in
private theorem charProb_affine {X S V : Type} [Fintype S] [Fintype V]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (ℓ : X → V) (χ : X → S)
    (p : Sym2 V → ℝ) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    charProb G ℓ p χ =
      (1 - p e / (((Fintype.card S : ℝ) - 1) / Fintype.card S)) *
        charProb G ℓ (Function.update p e 0) χ +
      (p e / (((Fintype.card S : ℝ) - 1) / Fintype.card S)) *
        charProb G ℓ (Function.update p e (((Fintype.card S : ℝ) - 1) / Fintype.card S)) χ := by
  classical
  unfold charProb
  simp_rw [extProb_affine hS G p e he]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

open Classical in
private theorem finite_box_bound {I : Type} [DecidableEq I] (s : Finset I) (b : ℝ) (hb : 0 < b)
    (f : (I → ℝ) → ℝ)
    (hlinear : ∀ p e, e ∈ s →
      f p = (1 - p e / b) * f (Function.update p e 0) +
        (p e / b) * f (Function.update p e b))
    (M : ℝ) (hcorner : ∀ p, (∀ e ∈ s, p e = 0 ∨ p e = b) → f p ≤ M)
    (p : I → ℝ) (hp : ∀ e ∈ s, 0 ≤ p e ∧ p e ≤ b) : f p ≤ M := by
  classical
  suffices ∀ t : Finset I, t ⊆ s →
      (∀ q, (∀ e ∈ s, 0 ≤ q e ∧ q e ≤ b) →
        (∀ e ∈ s, e ∉ t → q e = 0 ∨ q e = b) → f q ≤ M) by
    exact this s (Finset.Subset.refl _) p hp (fun e he hnot => (hnot he).elim)
  intro t
  induction t using Finset.induction_on with
  | empty =>
      intro _ q _ hq
      exact hcorner q (fun e he => hq e he (by simp))
  | @insert e t het ih =>
      intro hts q hq hfixed
      have hes : e ∈ s := hts (Finset.mem_insert_self _ _)
      have hts' : t ⊆ s := fun i hi => hts (Finset.mem_insert_of_mem hi)
      have hbound : ∀ a, a = 0 ∨ a = b → f (Function.update q e a) ≤ M := by
        intro a ha
        apply ih hts'
        · intro i hi
          by_cases hie : i = e
          · subst i
            simp only [Function.update_self]
            rcases ha with rfl | rfl <;> simp [hb.le]
          · simpa [Function.update_of_ne hie] using hq i hi
        · intro i hi hit
          by_cases hie : i = e
          · subst i
            simpa only [Function.update_self] using ha
          · simpa [Function.update_of_ne hie] using
              hfixed i hi (by simp [hie, hit])
      have hzero := hbound 0 (Or.inl rfl)
      have hone := hbound b (Or.inr rfl)
      have hq0 : 0 ≤ q e / b := div_nonneg (hq e hes).1 hb.le
      have hq1 : q e / b ≤ 1 := (div_le_one₀ hb).mpr (hq e hes).2
      rw [hlinear q e hes]
      calc
        _ ≤ (1 - q e / b) * M + (q e / b) * M :=
          add_le_add (mul_le_mul_of_nonneg_left hzero (sub_nonneg.mpr hq1))
            (mul_le_mul_of_nonneg_left hone hq0)
        _ = M := by ring

private theorem charProb_congr {X S V : Type} [Fintype S] [Fintype V]
    (G : SimpleGraph V) (ℓ : X → V) (χ : X → S) (p q : Sym2 V → ℝ)
    (hpq : ∀ e ∈ G.edgeSet, p e = q e) : charProb G ℓ p χ = charProb G ℓ q χ := by
  classical
  apply Finset.sum_congr rfl
  intro σ _
  unfold extProb
  congr 1
  apply Finset.prod_congr rfl
  intro e he
  rw [hpq e (SimpleGraph.mem_edgeFinset.mp he)]

private theorem box_upper {X S V : Type} [Fintype S] [Fintype V] [Nonempty X]
    (hS : 2 ≤ Fintype.card S) (G : SimpleGraph V) (hG : G.IsTree) (ℓ : X → V) (χ : X → S)
    (p : Sym2 V → ℝ) (hp : InBox (S := S) G p) :
    charProb G ℓ p χ ≤ (((Fintype.card S : ℝ) ^ (charLength G ℓ χ + 1))⁻¹) := by
  classical
  apply finite_box_bound G.edgeFinset
    (((Fintype.card S : ℝ) - 1) / Fintype.card S)
    (div_pos (card_sub_one_pos hS) (card_pos hS)) (fun p => charProb G ℓ p χ)
    (fun p e he => charProb_affine hS G ℓ χ p e he) _ _ p
    (fun e he => hp e (SimpleGraph.mem_edgeFinset.mp he))
  intro q hq
  let A := G.edgeFinset.filter (fun e => q e = ((Fintype.card S : ℝ) - 1) / Fintype.card S)
  have heq : charProb G ℓ q χ = charProb G ℓ
      (fun e => if e ∈ A then ((Fintype.card S : ℝ) - 1) / Fintype.card S else 0) χ := by
    apply charProb_congr
    intro e he
    have he' := SimpleGraph.mem_edgeFinset.mpr he
    dsimp [A]
    rcases hq e he' with h | h <;> simp [h, he']
  rw [heq]
  exact corner_upper hS G hG ℓ χ A (Finset.filter_subset _ _)
variable {X S : Type} [Fintype S]

/-- **Theorem 1, rooted** (Tuffley and Steel 1997, equation (13)): for `r ≥ 2` states and a rooted
phylogenetic tree, whose root may have degree two or be a labelled leaf, the maximum of
`P[χ | T, p]` over the box `0 ≤ p e ≤ (r - 1) / r` is attained and equals `r ^ (-(l(χ, T) + 1))`.

Source: Tuffley and Steel (1997), Theorem 1. -/
public theorem isGreatest_charProb_rooted (hS : 2 ≤ Fintype.card S)
    (T : RootedPhyloTree X) (χ : X → S) :
    IsGreatest {P | ∃ p, InBox (S := S) T.G p ∧ P = charProb T.G T.label p χ}
      (((Fintype.card S : ℝ) ^ (charLength T.G T.label χ + 1))⁻¹) := by
  classical
  let : Nonempty X := rooted_taxa_nonempty T
  have hupper : ∀ p, InBox (S := S) T.G p → charProb T.G T.label p χ ≤
      (((Fintype.card S : ℝ) ^ (charLength T.G T.label χ + 1))⁻¹) :=
    fun p hp => box_upper hS T.G T.isTree T.label χ p hp
  obtain ⟨p, hp, hle⟩ := exists_probability_ge hS T.G T.label T.label_injective χ
  refine ⟨⟨p, hp, le_antisymm hle (hupper p hp)⟩, ?_⟩
  rintro P ⟨q, hq, rfl⟩
  exact hupper q hq

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
