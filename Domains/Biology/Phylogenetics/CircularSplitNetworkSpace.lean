/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.CircularSplitSystems
public import MathlibExt.Geometry.CATZeroSpaceSharedDefs
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Tactic.FunProp

/-! # Orthants and normalized circular network space

The metric uses lengths of paths through shared orthants, not the chord distance in
ambient coordinates. The normalized link is realized in the same split coordinates.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§3–4.
-/

@[expose] public section

open Set

namespace Domains.Biology.Phylogenetics.CircularSplitNetworks

/-- The set of internal splits displayed by an order, i.e. all its polygon diagonals.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2. -/
noncomputable def chamber {n : ℕ} (π : CircularOrder n) : Finset (InternalSplit n) := by
  classical
  letI := Fintype.ofFinite (InternalSplit n)
  exact Finset.univ.filter fun s => Displays π s.val

/-- A split is in the chamber exactly when the corresponding order displays it.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2. -/
theorem mem_chamber {n : ℕ} (π : CircularOrder n) (s : InternalSplit n) :
    s ∈ chamber π ↔ Displays π s.val := by
  classical
  simp [chamber]

/-- The distinct maximal split sets corresponding to the orthants.

Derived here: taking a set of split sets counts each orthant only once.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2 and Theorem 7. -/
noncomputable def chambers (n : ℕ) : Set (Finset (InternalSplit n)) := Set.range (@chamber n)

/-- The closed coordinate orthant of a circular order. Coordinates outside the
chamber vanish; all coordinates are nonnegative.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2 and Proposition 4. -/
def orthant {n : ℕ} (π : CircularOrder n) : Set (InternalSplit n → ℝ) :=
  {w | (∀ s, 0 ≤ w s) ∧ ∀ s, s ∉ chamber π → w s = 0}

/-- The circular network cone embedded in split coordinates, as the union of its
coordinate orthants. Using one coordinate per split identifies shared faces.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Proposition 4. -/
def cone (n : ℕ) : Set (InternalSplit n → ℝ) := ⋃ π : CircularOrder n, orthant π

/-- The nonnegative sum of all internal weights of a point in a circular orthant.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.3. -/
noncomputable def totalWeight {n : ℕ} (w : InternalSplit n → ℝ) : ℝ := by
  classical
  letI := Fintype.ofFinite (InternalSplit n)
  exact ∑ s, w s

/-- The normalized link of the cone, with total internal weight one.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.3 and Proposition 5. -/
def link (n : ℕ) : Set (InternalSplit n → ℝ) := {w ∈ cone n | totalWeight w = 1}

/-- A nonempty circular internal split set gives a face of the normalized link.
Its dimension is the cardinality of the set minus one.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Proposition 5. -/
def faces (n : ℕ) : Set (Finset (InternalSplit n)) := {S | S.Nonempty ∧ IsCircular S}

/-- Faces of cardinality one less than the chamber cardinality are ridges.
This counts distinct faces, not chamber–face incidences.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 7. -/
def ridges (n : ℕ) : Set (Finset (InternalSplit n)) :=
  {S ∈ faces n | S.card + 1 = diagonalCount n}

/-- Faces with two distinct internal splits are the edges of the normalized link.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 7 and Corollary 8. -/
def edges (n : ℕ) : Set (Finset (InternalSplit n)) := {S ∈ faces n | S.card = 2}

/-- The positive coordinates of a point in a given orthant use only that chamber's
splits. In particular, the number of positive coordinates cannot exceed its size.

Derived here from the vanishing equations defining the orthant.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3.2 and Proposition 4. -/
theorem card_posSupport_le {n : ℕ} (π : CircularOrder n) (w : InternalSplit n → ℝ)
    (hw : w ∈ orthant π) : Nat.card {s // 0 < w s} ≤ (chamber π).card := by
  classical
  let f : {s // 0 < w s} → ↥(chamber π) := fun s =>
    ⟨s.val, by
      by_contra h
      exact s.property.ne' (hw.2 s.val h)⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun z : ↥(chamber π) => z.val) h)
  have hc : Nat.card ↥(chamber π) = (chamber π).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hc]
  exact Nat.card_le_card_of_injective f hf

/-- Every pair of distinct internal splits gives an edge of the normalized link.

Derived here by applying the four-block circular ordering to their stored sides.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 7 and Corollary 8. -/
theorem pair_splits_circular {n : ℕ} (s t : InternalSplit n) (hst : s ≠ t) :
    ({s, t} : Finset (InternalSplit n)) ∈ edges n := by
  have hs : s.val.Nonempty := Finset.card_pos.mp (by have h := s.property.2.1; omega)
  have ht : t.val.Nonempty := Finset.card_pos.mp (by have h := t.property.2.1; omega)
  obtain ⟨π, hπs, hπt⟩ := exists_order_displays_pair hs ht
  refine ⟨⟨Finset.insert_nonempty _ _, π, ?_⟩, ?_⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hπs
    · exact hπt
  · have hmem : s ∉ ({t} : Finset (InternalSplit n)) := by
      simpa only [Finset.mem_singleton] using hst
    exact (Finset.card_insert_of_notMem hmem).trans (by simp)

/-- A single internal split always gives a vertex.

Derived here from the four-block ordering applied twice to the same split.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 7. -/
theorem singleton_mem_faces {n : ℕ} (s : InternalSplit n) : {s} ∈ faces n := by
  have hs : s.val.Nonempty := Finset.card_pos.mp (by have h := s.property.2.1; omega)
  obtain ⟨π, hπ, _⟩ := exists_order_displays_pair hs hs
  exact ⟨Finset.singleton_nonempty _, π, fun u hu => (Finset.mem_singleton.mp hu).symm ▸ hπ⟩

/-- The number of vertices equals the number of nontrivial splits.

Derived here by the bijection sending a split to its singleton face.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 7. -/
theorem card_link_vertices (n : ℕ) (hn : 2 ≤ n) :
    Nat.card {S : Finset (InternalSplit n) // S ∈ faces n ∧ S.card = 1} = splitCount n := by
  let f (s : InternalSplit n) : {S : Finset (InternalSplit n) // S ∈ faces n ∧ S.card = 1} :=
    ⟨{s}, singleton_mem_faces s, Finset.card_singleton s⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      exact Finset.singleton_injective (congrArg Subtype.val h)
    · intro ⟨S, _, hc⟩
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨s, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), card_internalSplit n hn]

/-- The edges of the link are exactly the two-element sets of internal splits.
Their number is `splitCount n` choose two for at least three taxa.

Derived here by counting the two-element subsets of the coordinate index set.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Theorem 7 and Corollary 8. -/
theorem card_link_edges (n : ℕ) (hn : 2 ≤ n) : Nat.card (edges n) = (splitCount n).choose 2 := by
  classical
  let _ := Fintype.ofFinite (InternalSplit n)
  let U : Finset (InternalSplit n) := Finset.univ
  have hm (S : Finset (InternalSplit n)) : S ∈ edges n ↔ S ∈ U.powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    constructor
    · intro h
      exact ⟨Finset.subset_univ _, h.2⟩
    · rintro ⟨_, hs⟩
      obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.mp hs
      exact pair_splits_circular s t hst
  let e : edges n ≃ ↥(U.powersetCard 2) := Equiv.subtypeEquivRight hm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]
  change (Finset.univ : Finset (InternalSplit n)).card.choose 2 = _
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_internalSplit n hn]

/-- The standard coordinate vector for a vertex split.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Proposition 5. -/
def vertexVector {n : ℕ} (s : InternalSplit n) : InternalSplit n → ℝ := fun r =>
  if r = s then 1 else 0

/-- Embed the vertex-split labels in the standard coordinate basis.

Derived here by inspecting the coordinate indexed by a split itself.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, Propositions 4–5. -/
def vertexEmbedding (n : ℕ) : InternalSplit n ↪ (InternalSplit n → ℝ) :=
  ⟨vertexVector, by
    intro s t h
    by_contra hne
    have ha := congrFun h s
    norm_num [vertexVector, hne] at ha⟩

/-- For three labels the cone is the singleton zero vector and its normalized link is empty.

Derived here: a point with no internal split coordinates has total internal weight zero.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§3.2–3.3. -/
theorem cone_three_and_link_empty : cone 2 = {0} ∧ link 2 = ∅ := by
  let _ := isEmpty_internalSplit_three
  have hz (w : InternalSplit 2 → ℝ) : w = 0 := funext fun s => isEmptyElim s
  constructor
  · ext w
    refine ⟨fun _ => hz w, fun _ => ?_⟩
    rw [hz w]
    simp only [cone, Set.mem_iUnion]
    exact ⟨Equiv.refl _, fun _ => le_rfl, fun _ _ => rfl⟩
  · ext w
    simp only [link, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hw
    have h : totalWeight w = 0 := by
      classical
      unfold totalWeight
      exact Finset.sum_of_isEmpty (f := w) _
    rw [h] at hw
    exact zero_ne_one hw.2

/-- Two points share an orthant when a single circular order displays both supports.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§3.2–3.3. -/
def sameOrthant {n : ℕ} (x y : cone n) : Prop :=
  ∃ π : CircularOrder n, x.val ∈ orthant π ∧ y.val ∈ orthant π

/-- The Euclidean chord length between two cone points in split coordinates.
It is the length of an admissible orthant segment only when `sameOrthant x y` holds.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §3 and Proposition 6. -/
noncomputable def segmentLength {n : ℕ} (x y : cone n) : ℝ := by
  classical
  letI := Fintype.ofFinite (InternalSplit n)
  exact Real.sqrt (∑ s : InternalSplit n, (x.val s - y.val s) ^ 2)

/-- Intrinsic Euclidean orthant distance: infimum of polygonal path lengths taking
one segment at a time inside a shared orthant.

Derived here using the same segmented-distance convention as in BHV tree space.

Source: Devadoss and Petti, <https://arxiv.org/abs/1607.06978v1>, §§3.1–3.3 and Proposition 6. -/
noncomputable def coneDist {n : ℕ} (x y : cone n) : ℝ :=
  sInf {L | ∃ (k : ℕ) (p : Fin (k + 1) → cone n), p 0 = x ∧ p (Fin.last k) = y ∧
    (∀ i : Fin k, sameOrthant (p i.castSucc) (p i.succ)) ∧
      L = ∑ i : Fin k, segmentLength (p i.castSucc) (p i.succ)}

end Domains.Biology.Phylogenetics.CircularSplitNetworks
