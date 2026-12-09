/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Prod.Basic

/-!
# Edge counts on the weight levels of the cumomer cascade

Weight-conserving edges of unimolecular, assembly and splitting reactions on each
positive weight level of the cumomer cascade, cumomer node counts per level, and the
assembly inputs of the product nodes not fed from the same level.

Source: M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling
networks", BMC Bioinformatics 8 (2007), 315, https://doi.org/10.1186/1471-2105-8-315,
Definitions 1, 2 and 4, Lemma 2 and the appendix proof of Lemma 1.
-/

@[expose] public section

namespace WantedExt.Biology.CumomerCascadeEdgeCountsWanted

/-- The weight-conserving edges on weight level `k` of a unimolecular reaction transporting every
position in `pool` by the injective atom map `f`: the pairs `(S, f(S))` for the `k`-element
sets `S` of positions in `pool`. A cumomer is its finite set of labeled positions; positions
outside that set are wildcards, and its weight is the set's cardinality. -/
def unimolecularEdges {α β : Type*} [DecidableEq α] [DecidableEq β]
    (pool : Finset α) (f : α ↪ β) (k : ℕ) : Finset (Finset α × Finset β) :=
  (pool.powersetCard k).image fun labels => (labels, labels.map f)

/-- The weight-conserving assembly edges on weight level `k` from two substrate roles to their
product. The atom maps identify each substrate's positions in the product. A label set
entirely in one fragment gives a same-level edge; the other substrate is all wildcard. The sum
tags keep substrate roles distinct even when the two pools are the same chemical species. -/
def assemblyEdges {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (a : α ↪ γ) (b : β ↪ γ) (k : ℕ) :
    Finset ((Finset α ⊕ Finset β) × Finset γ) :=
  ((A.powersetCard k).image fun labels => (Sum.inl labels, labels.map a)) ∪
    ((B.powersetCard k).image fun labels => (Sum.inr labels, labels.map b))

/-- The weight-conserving splitting edges on weight level `k`. Reversing the assembly edges retains
exactly the splits whose labeled positions all lie in one fragment. Splits that decrease weight are
not edges of this level. -/
def splittingEdges {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (a : α ↪ γ) (b : β ↪ γ) (k : ℕ) :
    Finset (Finset γ × (Finset α ⊕ Finset β)) :=
  (assemblyEdges A B a b k).image Prod.swap

/-- For substrate position sets A and B with injective atom maps a and b, the assembly inputs of a
product label set L are exactly the pairs (S, T) with S ⊆ A, T ⊆ B and a(S) ∪ b(T) = L. An empty
label set denotes an all-wildcard substrate; a nonempty set denotes a node at its cardinality's
weight level. -/
def assemblyInputs {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (a : α ↪ γ) (b : β ↪ γ) (labels : Finset γ) :
    Finset (Finset α × Finset β) :=
  (A.powerset.product B.powerset).filter fun inputs =>
    inputs.1.map a ∪ inputs.2.map b = labels

/-- On each positive weight level `k` of the cumomer cascade, a unimolecular reaction of
width `s` has `s.choose k` edges, and assembly or splitting with widths `q` and `r` has
`q.choose k + r.choose k` edges. For a reversible reaction these are the separate forward
and backward counts. A pool of `s` positions has `s.choose k` cumomer nodes.

Here widths are finite position-set cardinalities, atom maps are injective, and their
product images are disjoint. The product pool consists of their union, so its width is
`A.card + B.card`. Its node count bounds the same-level incoming edge count, equivalently
`A.card.choose k + B.card.choose k ≤ (A.card + B.card).choose k`. Every remaining product
node has assembly inputs, and every such input pair consists of two positive-weight
cumomers with weights strictly below `k` and summing to `k`. Weight zero is excluded, as
in the translation that removes all-wildcard nodes; no upper bound on `k` is required.

Source: M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling
networks", BMC Bioinformatics 8 (2007), 315, https://doi.org/10.1186/1471-2105-8-315,
Definitions 1, 2 and 4, Lemma 2 and the appendix proof of Lemma 1. -/
public theorem edge_counts_on_weight_levels {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A : Finset α) (B : Finset β) (a : α ↪ γ) (b : β ↪ γ)
    (hdisjoint : Disjoint (A.map a) (B.map b)) (k : ℕ) (hk : 0 < k) :
    let C := A.map a ∪ B.map b
    let E := assemblyEdges A B a b k
    (unimolecularEdges A a k).card = A.card.choose k ∧
    E.card = A.card.choose k + B.card.choose k ∧
    (splittingEdges A B a b k).card = A.card.choose k + B.card.choose k ∧
    (∀ pool : Finset γ, (pool.powersetCard k).card = pool.card.choose k) ∧
    (C.powersetCard k).card = (A.card + B.card).choose k ∧
    A.card.choose k + B.card.choose k ≤ (A.card + B.card).choose k ∧
    E.card ≤ (C.powersetCard k).card ∧
    (∀ labels ∈ C.powersetCard k \ E.image Prod.snd,
      (assemblyInputs A B a b labels).Nonempty ∧
      ∀ inputs ∈ assemblyInputs A B a b labels,
        0 < inputs.1.card ∧ inputs.1.card < k ∧
        0 < inputs.2.card ∧ inputs.2.card < k ∧
        inputs.1.card + inputs.2.card = k) := by
  have hcard_pow : ∀ pool : Finset γ, (pool.powersetCard k).card = pool.card.choose k :=
    fun pool => Finset.card_powersetCard k pool
  have huni : (unimolecularEdges A a k).card = A.card.choose k := by
    have hinj : Function.Injective (fun labels : Finset α => (labels, labels.map a)) := by
      intro S T h
      simpa using congrArg Prod.fst h
    simp only [unimolecularEdges, Finset.card_image_of_injective _ hinj,
      Finset.card_powersetCard]
  have hasm : (assemblyEdges A B a b k).card = A.card.choose k + B.card.choose k := by
    have hinl : Function.Injective
        (fun labels : Finset α =>
          ((Sum.inl labels : Finset α ⊕ Finset β), labels.map a)) := by
      intro S T h
      simpa using congrArg Prod.fst h
    have hinr : Function.Injective
        (fun labels : Finset β =>
          ((Sum.inr labels : Finset α ⊕ Finset β), labels.map b)) := by
      intro S T h
      simpa using congrArg Prod.fst h
    have hdisjLR : Disjoint
        ((A.powersetCard k).image fun labels : Finset α => (Sum.inl labels, labels.map a))
        ((B.powersetCard k).image fun labels : Finset β => (Sum.inr labels, labels.map b)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨_, -, hT⟩ := Finset.mem_image.mp hx2
      simpa using congrArg Prod.fst hT
    simp only [assemblyEdges, Finset.card_union_of_disjoint hdisjLR,
      Finset.card_image_of_injective _ hinl, Finset.card_image_of_injective _ hinr,
      Finset.card_powersetCard]
  have hspl : (splittingEdges A B a b k).card = A.card.choose k + B.card.choose k := by
    rw [splittingEdges, Finset.card_image_of_injective _ Prod.swap_injective]
    exact hasm
  have hCcard : (A.map a ∪ B.map b).card = A.card + B.card := by
    simp only [Finset.card_union_of_disjoint hdisjoint, Finset.card_map]
  have hCpow : ((A.map a ∪ B.map b).powersetCard k).card = (A.card + B.card).choose k := by
    simp only [Finset.card_powersetCard, hCcard]
  have hmixed : ∀ (S : Finset α) (T : Finset β),
      S ∈ A.powersetCard k → T ∈ B.powersetCard k →
      S.map a = T.map b → False := by
    intro S T hSmem hTmem heq
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hSmem).2
    have hSsub : S ⊆ A := (Finset.mem_powersetCard.mp hSmem).1
    have hTsub : T ⊆ B := (Finset.mem_powersetCard.mp hTmem).1
    have hne : (S.map a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_map, hScard]
      exact hk
    obtain ⟨c, hc⟩ := hne
    have hcA : c ∈ A.map a := Finset.map_subset_map.mpr hSsub hc
    have hcT : c ∈ T.map b := heq ▸ hc
    have hcB : c ∈ B.map b := Finset.map_subset_map.mpr hTsub hcT
    exact Finset.disjoint_left.mp hdisjoint hcA hcB
  have hmaps : Set.MapsTo (Prod.snd : (Finset α ⊕ Finset β) × Finset γ → Finset γ)
      ↑(assemblyEdges A B a b k) ↑((A.map a ∪ B.map b).powersetCard k) := by
    intro x hx
    have hxE : x ∈ assemblyEdges A B a b k := Finset.mem_coe.mp hx
    simp only [assemblyEdges, Finset.mem_union, Finset.mem_image] at hxE
    obtain ⟨S, hSmem, rfl⟩ | ⟨T, hTmem, rfl⟩ := hxE
    · have hScard : S.card = k := (Finset.mem_powersetCard.mp hSmem).2
      have hSsub : S ⊆ A := (Finset.mem_powersetCard.mp hSmem).1
      have hsub' : S.map a ⊆ A.map a ∪ B.map b :=
        (Finset.map_subset_map.mpr hSsub).trans Finset.subset_union_left
      have hcard' : (S.map a).card = k := by
        simpa [Finset.card_map] using hScard
      have hmem : S.map a ∈ (A.map a ∪ B.map b).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨hsub', hcard'⟩
      exact Finset.mem_coe.mpr hmem
    · have hTcard : T.card = k := (Finset.mem_powersetCard.mp hTmem).2
      have hTsub : T ⊆ B := (Finset.mem_powersetCard.mp hTmem).1
      have hsub' : T.map b ⊆ A.map a ∪ B.map b :=
        (Finset.map_subset_map.mpr hTsub).trans Finset.subset_union_right
      have hcard' : (T.map b).card = k := by
        simpa [Finset.card_map] using hTcard
      have hmem : T.map b ∈ (A.map a ∪ B.map b).powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨hsub', hcard'⟩
      exact Finset.mem_coe.mpr hmem
  have hinjOn : Set.InjOn (Prod.snd : (Finset α ⊕ Finset β) × Finset γ → Finset γ)
      ↑(assemblyEdges A B a b k) := by
    intro x hx y hy hxy
    have hxE : x ∈ assemblyEdges A B a b k := Finset.mem_coe.mp hx
    have hyE : y ∈ assemblyEdges A B a b k := Finset.mem_coe.mp hy
    simp only [assemblyEdges, Finset.mem_union, Finset.mem_image] at hxE hyE
    obtain ⟨S, hSmem, rfl⟩ | ⟨S, hSmem, rfl⟩ := hxE
    · obtain ⟨T, hTmem, rfl⟩ | ⟨T, hTmem, rfl⟩ := hyE
      · have hxy' : S.map a = T.map a := hxy
        have hST : S = T := Finset.map_injective a hxy'
        rw [hST]
      · have hxy' : S.map a = T.map b := hxy
        exfalso
        exact hmixed S T hSmem hTmem hxy'
    · obtain ⟨T, hTmem, rfl⟩ | ⟨T, hTmem, rfl⟩ := hyE
      · have hxy' : S.map b = T.map a := hxy
        exfalso
        exact hmixed T S hTmem hSmem hxy'.symm
      · have hxy' : S.map b = T.map b := hxy
        have hST : S = T := Finset.map_injective b hxy'
        rw [hST]
  have hle : (assemblyEdges A B a b k).card ≤ ((A.map a ∪ B.map b).powersetCard k).card :=
    Finset.card_le_card_of_injOn
      (Prod.snd : (Finset α ⊕ Finset β) × Finset γ → Finset γ) hmaps hinjOn
  have hchoose_le : A.card.choose k + B.card.choose k ≤ (A.card + B.card).choose k := by
    omega
  have hrem : ∀ labels ∈ (A.map a ∪ B.map b).powersetCard k \
      (assemblyEdges A B a b k).image Prod.snd,
      (assemblyInputs A B a b labels).Nonempty ∧
      ∀ inputs ∈ assemblyInputs A B a b labels,
        0 < inputs.1.card ∧ inputs.1.card < k ∧
        0 < inputs.2.card ∧ inputs.2.card < k ∧
        inputs.1.card + inputs.2.card = k := by
    intro labels hlabels
    rw [Finset.mem_sdiff] at hlabels
    obtain ⟨hmemC, hnotE⟩ := hlabels
    have hlabsub : labels ⊆ A.map a ∪ B.map b := (Finset.mem_powersetCard.mp hmemC).1
    have hlabcard : labels.card = k := (Finset.mem_powersetCard.mp hmemC).2
    have hunion : (A.filter (fun x => a x ∈ labels)).map a ∪
        (B.filter (fun y => b y ∈ labels)).map b = labels := by
      ext c
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter]
      constructor
      · intro h
        obtain ⟨x, ⟨_, hxlab⟩, rfl⟩ | ⟨y, ⟨_, hylab⟩, rfl⟩ := h
        · exact hxlab
        · exact hylab
      · intro hc
        have hcC : c ∈ A.map a ∪ B.map b := hlabsub hc
        simp only [Finset.mem_union, Finset.mem_map] at hcC
        obtain ⟨x, hxA, rfl⟩ | ⟨y, hyB, rfl⟩ := hcC
        · exact Or.inl ⟨x, ⟨hxA, hc⟩, rfl⟩
        · exact Or.inr ⟨y, ⟨hyB, hc⟩, rfl⟩
    have hne : (assemblyInputs A B a b labels).Nonempty := by
      refine ⟨((A.filter (fun x => a x ∈ labels)), (B.filter (fun y => b y ∈ labels))), ?_⟩
      have h1 : (A.filter (fun x => a x ∈ labels)) ∈ A.powerset :=
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have h2 : (B.filter (fun y => b y ∈ labels)) ∈ B.powerset :=
        Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have hmem : ((A.filter (fun x => a x ∈ labels)),
          (B.filter (fun y => b y ∈ labels))) ∈ A.powerset ×ˢ B.powerset :=
        Finset.mem_product.mpr ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨hmem, hunion⟩
    refine ⟨hne, ?_⟩
    intro inputs hinputs
    have hmemF : inputs ∈ Finset.filter
        (fun i : Finset α × Finset β => i.1.map a ∪ i.2.map b = labels)
        (A.powerset ×ˢ B.powerset) := hinputs
    obtain ⟨hprod, hun⟩ := Finset.mem_filter.mp hmemF
    obtain ⟨hpow1, hpow2⟩ := Finset.mem_product.mp hprod
    have hsub1 : inputs.1 ⊆ A := Finset.mem_powerset.mp hpow1
    have hsub2 : inputs.2 ⊆ B := Finset.mem_powerset.mp hpow2
    have hdisjI : Disjoint (inputs.1.map a) (inputs.2.map b) :=
      Disjoint.mono (Finset.map_subset_map.mpr hsub1) (Finset.map_subset_map.mpr hsub2)
        hdisjoint
    have hsum : inputs.1.card + inputs.2.card = k := by
      have hcardU : (inputs.1.map a ∪ inputs.2.map b).card =
          inputs.1.card + inputs.2.card := by
        simp only [Finset.card_union_of_disjoint hdisjI, Finset.card_map]
      rw [hun, hlabcard] at hcardU
      exact hcardU.symm
    have hpos1 : 0 < inputs.1.card := by
      rw [Nat.pos_iff_ne_zero]
      intro h00
      have hempty : inputs.1 = ∅ := Finset.card_eq_zero.mp h00
      rw [hempty, Finset.map_empty, Finset.empty_union] at hun
      have hTcard : inputs.2.card = k := by
        rw [← hlabcard, ← hun, Finset.card_map]
      have hTmem : inputs.2 ∈ B.powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨hsub2, hTcard⟩
      have hedge : (Sum.inr inputs.2, inputs.2.map b) ∈ assemblyEdges A B a b k := by
        simp only [assemblyEdges, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨inputs.2, hTmem, rfl⟩
      have himg : labels ∈ (assemblyEdges A B a b k).image Prod.snd :=
        Finset.mem_image.mpr ⟨_, hedge, hun⟩
      exact hnotE himg
    have hpos2 : 0 < inputs.2.card := by
      rw [Nat.pos_iff_ne_zero]
      intro h00
      have hempty : inputs.2 = ∅ := Finset.card_eq_zero.mp h00
      rw [hempty, Finset.map_empty, Finset.union_empty] at hun
      have hScard : inputs.1.card = k := by
        rw [← hlabcard, ← hun, Finset.card_map]
      have hSmem : inputs.1 ∈ A.powersetCard k :=
        Finset.mem_powersetCard.mpr ⟨hsub1, hScard⟩
      have hedge : (Sum.inl inputs.1, inputs.1.map a) ∈ assemblyEdges A B a b k := by
        simp only [assemblyEdges, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨inputs.1, hSmem, rfl⟩
      have himg : labels ∈ (assemblyEdges A B a b k).image Prod.snd :=
        Finset.mem_image.mpr ⟨_, hedge, hun⟩
      exact hnotE himg
    exact ⟨hpos1, by omega, hpos2, by omega, hsum⟩
  refine ⟨huni, hasm, hspl, hcard_pow, hCpow, hchoose_le, hle, hrem⟩

end WantedExt.Biology.CumomerCascadeEdgeCountsWanted
