/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Function

/-! # Functional-connectivity-preserving rewiring via bipartite networks

Signed edges are triples `(source, target, sign)`, with `true` for positive and `false`
for negative. Finsets exclude duplicate triples while allowing both signs at the same
ordered endpoints, including self-edges. Bipartite edges are ordered pairs of original
labels: the first and second coordinates belong to separate source and target copies,
even when their labels agree. Each side's node set is its endpoint support.

This module proves `reconstruction_isFRewiring`: for a finite directed signed network
with no isolated nodes, independently rewiring the positive and negative bipartite
components preserves the node set, the edge count and every signed degree while
changing the edge set.

Source: F. Iorio, M. Bernardo-Faura, A. Gobbi, T. Cokelaer, G. Jurman and
J. Saez-Rodriguez, "Efficient randomization of biological networks while preserving
functional characterization of individual nodes", BMC Bioinformatics 17 (2016), 542,
Methods, Preliminary notations and reduction proof, Proposition 1,
https://doi.org/10.1186/s12859-016-1402-1.
-/

@[expose] public section

namespace WantedExt.Biology.FunctionalConnectivityPreservingRewiringWanted

/-- The edge set of the bipartite component for the chosen sign $\ast$ (`true` for $+$, `false`
for $-$): $E^\ast = \{(a, b) : (a, b, \ast) \in E\}$. -/
def bipartiteComponent {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (sign : Bool) : Finset (α × α) :=
  (edges.filter fun e => e.2.2 = sign).image fun e => (e.1, e.2.1)

/-- A bipartite rewiring of an edge set $E$ is an edge set $E' \ne E$ with the same
source support $\{a : (a, b) \in E'\} = \{a : (a, b) \in E\}$ and the same target support
$\{b : (a, b) \in E'\} = \{b : (a, b) \in E\}$, such that every vertex $v$ has
$|\{(v, b) \in E'\}| = |\{(v, b) \in E\}|$ and $|\{(a, v) \in E'\}| = |\{(a, v) \in E\}|$. -/
def IsBipartiteRewiring {α : Type*} [DecidableEq α]
    (edges rewired : Finset (α × α)) : Prop :=
  rewired.image Prod.fst = edges.image Prod.fst ∧
    rewired.image Prod.snd = edges.image Prod.snd ∧
    (∀ v : α, (rewired.filter fun e => e.1 = v).card =
      (edges.filter fun e => e.1 = v).card) ∧
    (∀ v : α, (rewired.filter fun e => e.2 = v).card =
      (edges.filter fun e => e.2 = v).card) ∧
    rewired ≠ edges

/-- Undo the role relabelling by taking the union of both components' endpoint supports: for
edge sets $E_1, E_2$, the nodes
$\{a : (a, b) \in E_1 \cup E_2\} \cup \{b : (a, b) \in E_1 \cup E_2\}$. -/
def reconstructedNodes {α : Type*} [DecidableEq α]
    (positive negative : Finset (α × α)) : Finset α :=
  positive.image Prod.fst ∪ negative.image Prod.fst ∪
    positive.image Prod.snd ∪ negative.image Prod.snd

/-- Reconstruct signed edges from the positive and negative bipartite components: for edge sets
$E_1, E_2$, the edges $\{(a, b, +) : (a, b) \in E_1\} \cup \{(a, b, -) : (a, b) \in E_2\}$. -/
def reconstructedEdges {α : Type*} [DecidableEq α]
    (positive negative : Finset (α × α)) : Finset (α × α × Bool) :=
  (positive.image fun e => (e.1, e.2, true)) ∪
    (negative.image fun e => (e.1, e.2, false))

/-- Cardinality of the incoming star of a vertex for the chosen sign: $|\{(a, v, \ast) \in E\}|$. -/
def signedInDegree {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (v : α) (sign : Bool) : ℕ :=
  (edges.filter fun e => e.2.1 = v ∧ e.2.2 = sign).card

/-- Cardinality of the outgoing star of a vertex for the chosen sign: $|\{(v, b, \ast) \in E\}|$. -/
def signedOutDegree {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (v : α) (sign : Bool) : ℕ :=
  (edges.filter fun e => e.1 = v ∧ e.2.2 = sign).card

private theorem injective_tag {α : Type*} (sign : Bool) :
    Function.Injective (fun e : α × α => (e.1, e.2, sign)) := by
  intro a b h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  exact Prod.ext h1 h2

private theorem injOn_drop_sign {α : Type*} (edges : Finset (α × α × Bool))
    (sign : Bool) :
    Set.InjOn (fun e : α × α × Bool => (e.1, e.2.1))
      ↑(edges.filter fun e => e.2.2 = sign) := by
  intro a ha b hb h
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext h1 (Prod.ext h2 (ha.2.trans hb.2.symm))

private theorem card_image_filter {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (hf : Set.InjOn f ↑s)
    (q : β → Prop) [DecidablePred q] (r : α → Prop) [DecidablePred r]
    (hqr : ∀ a, q (f a) ↔ r a) :
    ((s.image f).filter q).card = (s.filter r).card := by
  rw [Finset.filter_image]
  have hsub : ↑(s.filter r) ⊆ (↑s : Set α) :=
    fun x hx => Finset.mem_coe.mpr
      (Finset.mem_of_mem_filter x (Finset.mem_coe.mp hx))
  have hset : s.filter (fun a => q (f a)) = s.filter r :=
    Finset.filter_congr fun a _ => hqr a
  rw [hset]
  exact Finset.card_image_of_injOn (Set.InjOn.mono hsub hf)

private theorem filter_sign_union {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) :
    edges.filter (fun e => e.2.2 = true) ∪ edges.filter (fun e => e.2.2 = false)
      = edges := by
  ext e
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨he, -⟩ | ⟨he, -⟩) <;> exact he
  · intro he
    cases e.2.2
    · exact Or.inr ⟨he, rfl⟩
    · exact Or.inl ⟨he, rfl⟩

private theorem bipartite_image_fst {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (sign : Bool) :
    (bipartiteComponent edges sign).image Prod.fst
      = (edges.filter fun e => e.2.2 = sign).image Prod.fst := by
  simp only [bipartiteComponent, Finset.image_image]
  apply Finset.image_congr
  intro x _
  rfl

private theorem bipartite_image_snd {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (sign : Bool) :
    (bipartiteComponent edges sign).image Prod.snd
      = (edges.filter fun e => e.2.2 = sign).image (fun e => e.2.1) := by
  simp only [bipartiteComponent, Finset.image_image]
  apply Finset.image_congr
  intro x _
  rfl

private theorem filter_fuse_in {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (v : α) (sign : Bool) :
    (edges.filter fun e => e.2.2 = sign).filter (fun e => e.2.1 = v)
      = edges.filter fun e => e.2.1 = v ∧ e.2.2 = sign := by
  simp only [Finset.filter_filter]
  apply Finset.filter_congr
  intro e _
  exact and_comm

private theorem filter_fuse_out {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (v : α) (sign : Bool) :
    (edges.filter fun e => e.2.2 = sign).filter (fun e => e.1 = v)
      = edges.filter fun e => e.1 = v ∧ e.2.2 = sign := by
  simp only [Finset.filter_filter]
  apply Finset.filter_congr
  intro e _
  exact and_comm

private theorem filter_image_tag_ne {α : Type*} [DecidableEq α]
    (s : Finset (α × α)) (tag : Bool) (P : (α × α × Bool) → Prop)
    [DecidablePred P] (query : Bool) (hP : ∀ e, P e → e.2.2 = query)
    (h : tag ≠ query) :
    ((s.image fun e => (e.1, e.2, tag)).filter P) = ∅ := by
  apply Finset.filter_false_of_mem
  intro x hx
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hx
  intro hPx
  exact h (hP _ hPx)

private theorem image_tag_proj {α : Type*} [DecidableEq α]
    (s : Finset (α × α)) (sign : Bool) :
    (s.image fun e : α × α => (e.1, e.2, sign)).image
        (fun e : α × α × Bool => (e.1, e.2.1)) = s := by
  rw [Finset.image_image]
  have hcomp : (fun e : α × α × Bool => (e.1, e.2.1)) ∘
      (fun e : α × α => (e.1, e.2, sign)) = id := rfl
  rw [hcomp, Finset.image_id]

private theorem reconstructed_degrees_true {α : Type*} [DecidableEq α]
    (positive negative : Finset (α × α)) (v : α) :
    signedInDegree (reconstructedEdges positive negative) v true
        = (positive.filter fun e => e.2 = v).card ∧
      signedOutDegree (reconstructedEdges positive negative) v true
        = (positive.filter fun e => e.1 = v).card := by
  have hNegIn := filter_image_tag_ne negative false
    (fun e => e.2.1 = v ∧ e.2.2 = true) true (fun e he => he.2) (by decide)
  have hNegOut := filter_image_tag_ne negative false
    (fun e => e.1 = v ∧ e.2.2 = true) true (fun e he => he.2) (by decide)
  constructor
  · simp only [signedInDegree, reconstructedEdges, Finset.filter_union]
    rw [hNegIn, Finset.union_empty]
    exact card_image_filter _ _ (injective_tag true).injOn _ _ (fun e => by simp)
  · simp only [signedOutDegree, reconstructedEdges, Finset.filter_union]
    rw [hNegOut, Finset.union_empty]
    exact card_image_filter _ _ (injective_tag true).injOn _ _ (fun e => by simp)

private theorem reconstructed_degrees_false {α : Type*} [DecidableEq α]
    (positive negative : Finset (α × α)) (v : α) :
    signedInDegree (reconstructedEdges positive negative) v false
        = (negative.filter fun e => e.2 = v).card ∧
      signedOutDegree (reconstructedEdges positive negative) v false
        = (negative.filter fun e => e.1 = v).card := by
  have hPosIn := filter_image_tag_ne positive true
    (fun e => e.2.1 = v ∧ e.2.2 = false) false (fun e he => he.2) (by decide)
  have hPosOut := filter_image_tag_ne positive true
    (fun e => e.1 = v ∧ e.2.2 = false) false (fun e he => he.2) (by decide)
  constructor
  · simp only [signedInDegree, reconstructedEdges, Finset.filter_union]
    rw [hPosIn, Finset.empty_union]
    exact card_image_filter _ _ (injective_tag false).injOn _ _ (fun e => by simp)
  · simp only [signedOutDegree, reconstructedEdges, Finset.filter_union]
    rw [hPosOut, Finset.empty_union]
    exact card_image_filter _ _ (injective_tag false).injOn _ _ (fun e => by simp)

private theorem bipartite_degrees_true {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (v : α) :
    ((bipartiteComponent edges true).filter fun e => e.2 = v).card
        = signedInDegree edges v true ∧
      ((bipartiteComponent edges true).filter fun e => e.1 = v).card
        = signedOutDegree edges v true := by
  have hIn := card_image_filter (edges.filter fun e => e.2.2 = true)
    (fun e => (e.1, e.2.1)) (injOn_drop_sign edges true)
    (fun x => x.2 = v) (fun e => e.2.1 = v) (fun e => Iff.rfl)
  have hOut := card_image_filter (edges.filter fun e => e.2.2 = true)
    (fun e => (e.1, e.2.1)) (injOn_drop_sign edges true)
    (fun x => x.1 = v) (fun e => e.1 = v) (fun e => Iff.rfl)
  constructor
  · simp only [bipartiteComponent, signedInDegree]
    rw [hIn, filter_fuse_in]
  · simp only [bipartiteComponent, signedOutDegree]
    rw [hOut, filter_fuse_out]

private theorem bipartite_degrees_false {α : Type*} [DecidableEq α]
    (edges : Finset (α × α × Bool)) (v : α) :
    ((bipartiteComponent edges false).filter fun e => e.2 = v).card
        = signedInDegree edges v false ∧
      ((bipartiteComponent edges false).filter fun e => e.1 = v).card
        = signedOutDegree edges v false := by
  have hIn := card_image_filter (edges.filter fun e => e.2.2 = false)
    (fun e => (e.1, e.2.1)) (injOn_drop_sign edges false)
    (fun x => x.2 = v) (fun e => e.2.1 = v) (fun e => Iff.rfl)
  have hOut := card_image_filter (edges.filter fun e => e.2.2 = false)
    (fun e => (e.1, e.2.1)) (injOn_drop_sign edges false)
    (fun x => x.1 = v) (fun e => e.1 = v) (fun e => Iff.rfl)
  constructor
  · simp only [bipartiteComponent, signedInDegree]
    rw [hIn, filter_fuse_in]
  · simp only [bipartiteComponent, signedOutDegree]
    rw [hOut, filter_fuse_out]

/-- **Functional-connectivity-preserving rewiring, Proposition 1.**
For a finite directed signed network with no isolated nodes, independently rewiring
the positive and negative bipartite components preserves the original node set,
the total number of edges, and every vertex's four signed degrees, while changing
the signed edge set. The reconstructed edges have endpoints in the reconstructed
node set, so the result is an F-rewiring of the original network.
The finite interaction-network setting is explicit through `Finset` node and edge sets.

Source: F. Iorio, M. Bernardo-Faura, A. Gobbi, T. Cokelaer, G. Jurman and
J. Saez-Rodriguez, "Efficient randomization of biological networks while preserving
functional characterization of individual nodes", BMC Bioinformatics 17 (2016), 542,
Methods, Preliminary notations and reduction proof, Proposition 1,
https://doi.org/10.1186/s12859-016-1402-1. -/
public theorem reconstruction_isFRewiring {α : Type*} [DecidableEq α]
    (nodes : Finset α) (edges : Finset (α × α × Bool))
    (h_endpoints : ∀ e ∈ edges, e.1 ∈ nodes ∧ e.2.1 ∈ nodes)
    (h_no_isolated : ∀ v ∈ nodes, ∃ e ∈ edges, e.1 = v ∨ e.2.1 = v)
    (positive negative : Finset (α × α))
    (h_positive : IsBipartiteRewiring (bipartiteComponent edges true) positive)
    (h_negative : IsBipartiteRewiring (bipartiteComponent edges false) negative) :
    reconstructedNodes positive negative = nodes ∧
      (∀ e ∈ reconstructedEdges positive negative,
        e.1 ∈ reconstructedNodes positive negative ∧
          e.2.1 ∈ reconstructedNodes positive negative) ∧
      (reconstructedEdges positive negative).card = edges.card ∧
      reconstructedEdges positive negative ≠ edges ∧
      (∀ v ∈ nodes, ∀ sign : Bool,
        signedInDegree (reconstructedEdges positive negative) v sign =
            signedInDegree edges v sign ∧
          signedOutDegree (reconstructedEdges positive negative) v sign =
            signedOutDegree edges v sign)
    := by
  obtain ⟨hP_fst, hP_snd, hP_out, hP_in, hP_ne⟩ := h_positive
  obtain ⟨hN_fst, hN_snd, hN_out, hN_in, hN_ne⟩ := h_negative
  have hfilter := filter_sign_union edges
  have h1 : reconstructedNodes positive negative = nodes := by
    have hPf : positive.image Prod.fst
        = (edges.filter fun e => e.2.2 = true).image Prod.fst := by
      rw [hP_fst]
      exact bipartite_image_fst edges true
    have hPs : positive.image Prod.snd
        = (edges.filter fun e => e.2.2 = true).image (fun e => e.2.1) := by
      rw [hP_snd]
      exact bipartite_image_snd edges true
    have hNf : negative.image Prod.fst
        = (edges.filter fun e => e.2.2 = false).image Prod.fst := by
      rw [hN_fst]
      exact bipartite_image_fst edges false
    have hNs : negative.image Prod.snd
        = (edges.filter fun e => e.2.2 = false).image (fun e => e.2.1) := by
      rw [hN_snd]
      exact bipartite_image_snd edges false
    have hfst : (edges.filter fun e => e.2.2 = true).image Prod.fst ∪
        (edges.filter fun e => e.2.2 = false).image Prod.fst
        = edges.image Prod.fst := by
      rw [← Finset.image_union, hfilter]
    have hsnd : (edges.filter fun e => e.2.2 = true).image (fun e => e.2.1) ∪
        (edges.filter fun e => e.2.2 = false).image (fun e => e.2.1)
        = edges.image (fun e => e.2.1) := by
      rw [← Finset.image_union, hfilter]
    have hsupp : edges.image Prod.fst ∪ edges.image (fun e => e.2.1) = nodes := by
      ext v
      simp only [Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
        · exact (h_endpoints e he).1
        · exact (h_endpoints e he).2
      · intro hv
        obtain ⟨e, he, h1 | h2⟩ := h_no_isolated v hv
        · exact Or.inl ⟨e, he, h1⟩
        · exact Or.inr ⟨e, he, h2⟩
    simp only [reconstructedNodes]
    rw [hPf, hNf, hPs, hNs, hfst, Finset.union_assoc, hsnd, hsupp]
  have h2 : ∀ e ∈ reconstructedEdges positive negative,
      e.1 ∈ reconstructedNodes positive negative ∧
        e.2.1 ∈ reconstructedNodes positive negative := by
    intro e he
    simp only [reconstructedEdges, reconstructedNodes, Finset.mem_union,
      Finset.mem_image] at he ⊢
    obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := he
    · exact ⟨Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)),
        Or.inl (Or.inr ⟨a, ha, rfl⟩)⟩
    · exact ⟨Or.inl (Or.inl (Or.inr ⟨b, hb, rfl⟩)), Or.inr ⟨b, hb, rfl⟩⟩
  have hPcard : positive.card = (bipartiteComponent edges true).card := by
    rw [Finset.card_eq_sum_card_image Prod.fst positive,
      Finset.card_eq_sum_card_image Prod.fst (bipartiteComponent edges true),
      hP_fst]
    apply Finset.sum_congr rfl
    intro v _
    exact hP_out v
  have hNcard : negative.card = (bipartiteComponent edges false).card := by
    rw [Finset.card_eq_sum_card_image Prod.fst negative,
      Finset.card_eq_sum_card_image Prod.fst (bipartiteComponent edges false),
      hN_fst]
    apply Finset.sum_congr rfl
    intro v _
    exact hN_out v
  have hBpcardT : (bipartiteComponent edges true).card
      = (edges.filter fun e => e.2.2 = true).card := by
    simp only [bipartiteComponent]
    exact Finset.card_image_of_injOn (injOn_drop_sign edges true)
  have hBpcardF : (bipartiteComponent edges false).card
      = (edges.filter fun e => e.2.2 = false).card := by
    simp only [bipartiteComponent]
    exact Finset.card_image_of_injOn (injOn_drop_sign edges false)
  have hdisjR : Disjoint (positive.image fun e => (e.1, e.2, true))
      (negative.image fun e => (e.1, e.2, false)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hx2
    exact Bool.false_ne_true (congrArg (fun e => e.2.2) hb)
  have hdisjE : Disjoint (edges.filter fun e => e.2.2 = true)
      (edges.filter fun e => e.2.2 = false) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact Bool.false_ne_true (hx2.2.symm.trans hx1.2)
  have h3 : (reconstructedEdges positive negative).card = edges.card := by
    have hedge : (edges.filter fun e => e.2.2 = true).card
        + (edges.filter fun e => e.2.2 = false).card = edges.card := by
      have h := Finset.card_union_of_disjoint hdisjE
      rw [hfilter] at h
      exact h.symm
    simp only [reconstructedEdges]
    rw [Finset.card_union_of_disjoint hdisjR,
      Finset.card_image_of_injective _ (injective_tag true),
      Finset.card_image_of_injective _ (injective_tag false), hPcard, hNcard,
      hBpcardT, hBpcardF, hedge]
  have h4 : reconstructedEdges positive negative ≠ edges := by
    have hfil : ((positive.image fun e => (e.1, e.2, true)) ∪
        (negative.image fun e => (e.1, e.2, false))).filter
          (fun e => e.2.2 = true)
        = positive.image fun e => (e.1, e.2, true) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, hb, hb2⟩, hx⟩
        · exact ⟨a, ha, rfl⟩
        · rw [← hb2] at hx
          exact (Bool.false_ne_true hx).elim
      · intro hx
        refine ⟨Or.inl hx, ?_⟩
        obtain ⟨a, -, rfl⟩ := hx
        rfl
    have hrecT : bipartiteComponent (reconstructedEdges positive negative) true
        = positive := by
      simp only [bipartiteComponent, reconstructedEdges]
      rw [hfil]
      exact image_tag_proj positive true
    intro hcon
    have h := congrArg (fun s => bipartiteComponent s true) hcon
    rw [hrecT] at h
    exact hP_ne h
  have h5 : ∀ v ∈ nodes, ∀ sign : Bool,
      signedInDegree (reconstructedEdges positive negative) v sign
        = signedInDegree edges v sign ∧
      signedOutDegree (reconstructedEdges positive negative) v sign
        = signedOutDegree edges v sign := by
    intro v _ sign
    cases sign
    · obtain ⟨hrIn, hrOut⟩ := reconstructed_degrees_false positive negative v
      obtain ⟨heIn, heOut⟩ := bipartite_degrees_false edges v
      exact ⟨hrIn.trans ((hN_in v).trans heIn),
        hrOut.trans ((hN_out v).trans heOut)⟩
    · obtain ⟨hrIn, hrOut⟩ := reconstructed_degrees_true positive negative v
      obtain ⟨heIn, heOut⟩ := bipartite_degrees_true edges v
      exact ⟨hrIn.trans ((hP_in v).trans heIn),
        hrOut.trans ((hP_out v).trans heOut)⟩
  exact ⟨h1, h2, h3, h4, h5⟩

end WantedExt.Biology.FunctionalConnectivityPreservingRewiringWanted
