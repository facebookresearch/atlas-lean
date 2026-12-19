/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.PhylogeneticTreeSpaceDefs
public import MathlibExt.Combinatorics.Enumerative.PolygonSplitCounts
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Setoid.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-! # Split coordinates for the space of circular split networks

In a polygon on `m + 1` labels, position `i` labels the edge ending at vertex `i` in
positive cyclic order. The interval `(a, b]` therefore records one side of a chord. Always
storing the side avoiding label zero identifies both orientations of the same split.
The topology on networks is the quotient topology from the disjoint union of the closed
orthants, not a topology defined by pulling back the proposed embedding.
-/

@[expose] public section

namespace CircularSplitNetwork

open Finset SimpleGraph Set Topology

/-- On `m + 1` labels, a nontrivial unordered split is represented by the side avoiding zero:
this is a proper subset of the other `m` labels containing at least two elements.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.1 and 3.2, (3.1). -/
abbrev Split (m : ℕ) :=
  ↥(((Finset.univ : Finset (Fin (m + 1))).erase 0).properSubsetsOfCardAtLeastTwo)

open WantedExt.Biology.ComputationalBiology.PhylogeneticTreeSpaceWanted (IsThick) in
/-- On `m + 1` labelled leaves, a set `C` is a side indexing a nontrivial network split iff
it is a thick tree partition: `C` excludes leaf zero and both `C` and its complement contain
at least two leaves. This equivalence does not require a lower bound on `m`.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.1 and 3.2;
Billera, Holmes and Vogtmann, *Geometry of the Space of Phylogenetic Trees*, §3.2. -/
theorem mem_split_iff_isThick {m : ℕ} (C : Finset (Fin (m + 1))) :
    C ∈ ((Finset.univ : Finset (Fin (m + 1))).erase 0).properSubsetsOfCardAtLeastTwo ↔
      IsThick m C := by
  let U := (Finset.univ : Finset (Fin (m + 1))).erase 0
  have hU : U.card = m := by simp [U]
  change C ∈ U.properSubsetsOfCardAtLeastTwo ↔ _
  simp only [properSubsetsOfCardAtLeastTwo, Finset.mem_filter, Finset.mem_powerset, IsThick]
  constructor
  · rintro ⟨hsub, htwo, hne⟩
    have hcard := Finset.card_lt_card (lt_of_le_of_ne hsub hne)
    exact ⟨fun h => (Finset.mem_erase.mp (hsub h)).1 rfl, htwo, by omega⟩
  · rintro ⟨hz, htwo, hcomp⟩
    refine ⟨?_, htwo, ?_⟩
    · intro i hi
      exact Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hi), Finset.mem_univ _⟩
    · intro heq
      have := congrArg Finset.card heq
      omega

/-- For `m + 1 ≥ 3` labels, the number of nontrivial splits is
`2 ^ m - (m + 1) - 1`, with each unordered split counted once.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, (3.1). -/
theorem card_split {m : ℕ} (hm : 2 ≤ m) : Fintype.card (Split m) = 2 ^ m - (m + 1) - 1 := by
  have hc : ((Finset.univ : Finset (Fin (m + 1))).erase 0).card = m := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  rw [Fintype.card_coe, card_properSubsetsOfCardAtLeastTwo _ (by simpa only [hc] using hm), hc]
  omega

/-- Given a permutation `π` labelling the sides of an `(m + 1)`-gon, a chord with unordered
endpoints `a,b` cuts off the side `π((min a b, max a b])`; if this contains label zero,
use its complement. On coincident endpoints the same formula returns the empty set.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.2–2.3. -/
def chordSide {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Sym2 (Fin (m + 1)) → Finset (Fin (m + 1)) :=
  Sym2.lift ⟨fun a b =>
    let t := (Finset.Ioc (min a b) (max a b)).map π.toEmbedding
    if 0 ∈ t then tᶜ else t, fun a b => by simp only [min_comm a b, max_comm a b]⟩

/-- For the side labelling `π` of an `(m + 1)`-gon, its internal splits are the canonical
sides cut off by all unordered pairs of distinct nonadjacent vertices.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.3 and 3.2. -/
def chamberSplits {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Finset (Finset (Fin (m + 1))) :=
  (cycleGraph (m + 1))ᶜ.edgeFinset.image (chordSide π)

private theorem diagonal_rep {m : ℕ} {d : Sym2 (Fin (m + 1))}
    (hd : d ∈ (cycleGraph (m + 1))ᶜ.edgeFinset) : ∃ a b, a < b ∧ d = s(a, b) := by
  induction d using Sym2.inductionOn with
  | _ a b =>
    have hab := ((cycleGraph (m + 1)).compl_adj a b).mp (mem_edgeFinset.mp hd)
    rcases lt_or_gt_of_ne hab.1 with h | h
    · exact ⟨a, b, h, rfl⟩
    · exact ⟨b, a, h, Sym2.eq_swap⟩

private theorem chordSide_ordered {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    {a b : Fin (m + 1)} (h : a < b) :
    chordSide π s(a, b) = let t := (Finset.Ioc a b).map π.toEmbedding
                         if 0 ∈ t then tᶜ else t := by
  simp only [chordSide, Sym2.lift_mk, min_eq_left h.le, max_eq_right h.le]

private theorem chordSide_injOn {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    Set.InjOn (chordSide π) (cycleGraph (m + 1))ᶜ.edgeSet := by
  intro d hd e he h
  obtain ⟨a, b, hab, rfl⟩ := diagonal_rep (mem_edgeFinset.mpr hd)
  obtain ⟨u, v, huv, rfl⟩ := diagonal_rep (mem_edgeFinset.mpr he)
  rw [chordSide_ordered π hab, chordSide_ordered π huv] at h
  let A := (Finset.Ioc a b).map π.toEmbedding
  let B := (Finset.Ioc u v).map π.toEmbedding
  change (if 0 ∈ A then Aᶜ else A) = (if 0 ∈ B then Bᶜ else B) at h
  have hA : π 0 ∉ A := by simp [A]
  have hB : π 0 ∉ B := by simp [B]
  have hAB : A = B := by
    split at h <;> split at h
    · simpa using congrArg Compl.compl h
    · exact False.elim (hB (h ▸ Finset.mem_compl.mpr hA))
    · exact False.elim (hA (h.symm ▸ Finset.mem_compl.mpr hB))
    · exact h
  have hi := Finset.map_injective π.toEmbedding hAB
  have hb : b = v := le_antisymm
    (Finset.mem_Ioc.mp (hi ▸ Finset.mem_Ioc.mpr ⟨hab, le_rfl⟩)).2
    (Finset.mem_Ioc.mp (hi.symm ▸ Finset.mem_Ioc.mpr ⟨huv, le_rfl⟩)).2
  subst v
  have hc := congrArg Finset.card hi
  simp only [Fin.card_Ioc] at hc
  have ha : a = u := Fin.ext (by omega)
  subst u
  rfl

/-- For any side labelling of an `(m + 1)`-gon with `m + 1 ≥ 3`, its diagonal splits are
all distinct and their number is `(m + 1) * (m + 1 - 3) / 2`.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §§2.3 and 3.2. -/
theorem card_chamberSplits {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin (m + 1))) :
    (chamberSplits π).card = (m + 1) * (m + 1 - 3) / 2 := by
  rw [chamberSplits, Finset.card_image_of_injOn (by simpa using chordSide_injOn π)]
  exact card_edgeFinset_compl_cycleGraph (by omega)

/-- For the side labelling `π` of an `(m + 1)`-gon the closed orthant consists of the
nonnegative real split weights which vanish off the internal splits of that polygon.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2. -/
def orthant {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Set (Split m → ℝ) :=
  {w | (∀ s, 0 ≤ w s) ∧ ∀ s, s.val ∉ chamberSplits π → w s = 0}

private theorem isClosed_orthant {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : IsClosed (orthant π) := by
  simp only [orthant, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply s) continuous_const)

/-- A chart representative on `m + 1` labels consists of a polygon labelling `π` and a
nonnegative split-weight vector supported on its internal splits.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2. -/
abbrev Chart (m : ℕ) := Σ π : Equiv.Perm (Fin (m + 1)), ↥(orthant π)

/-- The glued space on `m + 1` labels is the quotient of the disjoint union of the polygon
orthants identifying representatives exactly when every split has the same weight.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, Proposition 4. -/
abbrev Space (m : ℕ) := Quotient (Setoid.ker (fun c : Chart m => c.2.val))

/-- The split coordinates of a point of the glued space on `m + 1` labels are the common
weight vector of its chart representatives, with zero on absent splits.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, Proposition 4. -/
def coordinates {m : ℕ} : Space m → Split m → ℝ :=
  Setoid.kerLift fun c : Chart m => c.2.val

/-- For `m + 1` labels the coordinate map of the glued space, with its quotient topology,
is a closed topological embedding into the real coordinate space indexed by nontrivial splits.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, Proposition 4;
closedness follows here from the finite closed-orthant description. -/
theorem isClosedEmbedding_coordinates (m : ℕ) :
    IsClosedEmbedding (coordinates (m := m)) := by
  let q : Chart m → Space m := Quotient.mk _
  have hq : Continuous q := continuous_quotient_mk'
  refine .of_continuous_injective_isClosedMap ?_ (Setoid.kerLift_injective _) ?_
  · apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    exact continuous_sigma fun _ => continuous_subtype_val
  · intro A hA
    have hi : coordinates '' A = ⋃ π : Equiv.Perm (Fin (m + 1)),
        Subtype.val '' ((fun w : orthant π => q ⟨π, w⟩) ⁻¹' A) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        induction x using Quotient.inductionOn with
        | _ c => exact Set.mem_iUnion.mpr ⟨c.1, c.2, hx, rfl⟩
      · intro hy
        obtain ⟨π, w, hw, rfl⟩ := Set.mem_iUnion.mp hy
        exact ⟨q ⟨π, w⟩, hw, rfl⟩
    rw [hi]
    exact isClosed_iUnion_of_finite fun π => (isClosed_orthant π).isClosedMap_subtype_val _
      (hA.preimage (hq.comp continuous_sigmaMk))

/-- For `m + 1 ≥ 3` labels, each network has at most `(m + 1) * (m + 1 - 3) / 2`
nonzero split coordinates, including on faces where several labellings represent it.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, before Proposition 4. -/
theorem card_support_le {m : ℕ} (hm : 2 ≤ m) (x : Space m) :
    (Finset.univ.filter fun s => coordinates x s ≠ 0).card ≤ (m + 1) * (m + 1 - 3) / 2 := by
  induction x using Quotient.inductionOn with
  | _ c =>
    let S := Finset.univ.filter fun s => c.2.val s ≠ 0
    change S.card ≤ _
    have hS : S.image Subtype.val ⊆ chamberSplits c.1 := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      by_contra habs
      exact (Finset.mem_filter.mp hs).2 (c.2.property.2 s habs)
    calc
      S.card = (S.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (chamberSplits c.1).card := Finset.card_le_card hS
      _ ≤ (cycleGraph (m + 1))ᶜ.edgeFinset.card := Finset.card_image_le
      _ = _ := card_edgeFinset_compl_cycleGraph (by omega)

private theorem chamberSplit_mem_index {m : ℕ} {π : Equiv.Perm (Fin (m + 1))}
    {t : Finset (Fin (m + 1))} (ht : t ∈ chamberSplits π) :
    t ∈ ((Finset.univ : Finset (Fin (m + 1))).erase 0).properSubsetsOfCardAtLeastTwo := by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨a, b, hab, rfl⟩ := diagonal_rep hd
  have hnon := (((cycleGraph (m + 1)).compl_adj a b).mp (mem_edgeFinset.mp hd)).2
  rw [cycleGraph_adj', Fin.sub_val_of_le hab.le, Fin.coe_sub_iff_lt.mpr hab] at hnon
  let A := (Finset.Ioc a b).map π.toEmbedding
  have hcard : A.card = b.val - a.val := by simp [A, Fin.card_Ioc]
  have hcomp : Aᶜ.card = m + 1 - (b.val - a.val) := by
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  have hother : ((Finset.univ : Finset (Fin (m + 1))).erase 0).card = m := by simp
  rw [chordSide_ordered π hab]
  let U := if 0 ∈ A then Aᶜ else A
  have hz : 0 ∉ U := by by_cases h : 0 ∈ A <;> simp [U, h]
  have hsize : 2 ≤ U.card ∧ U.card < m := by
    have hlt : a.val < b.val := hab
    dsimp only [U]; split <;> omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hsize.1, ?_⟩
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hz (h ▸ hx), Finset.mem_univ _⟩
  · intro heq
    change U = _ at heq
    have := congrArg Finset.card heq
    omega

/-- For `m + 1 ≥ 3` labels the support bound is attained in every polygon labelling `π`:
there is a network represented in that orthant with exactly `(m + 1) * (m + 1 - 3) / 2`
nonzero internal split weights.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, before Proposition 4. -/
theorem exists_full_support {m : ℕ} (hm : 2 ≤ m) (π : Equiv.Perm (Fin (m + 1))) :
    ∃ w : orthant π, (Finset.univ.filter fun s => w.val s ≠ 0).card =
      (m + 1) * (m + 1 - 3) / 2 := by
  let w (s : Split m) : ℝ := if s.val ∈ chamberSplits π then 1 else 0
  have hw : w ∈ orthant π := by
    refine ⟨fun s => ?_, fun s hs => by simp [w, hs]⟩
    dsimp [w]; split <;> norm_num
  refine ⟨⟨w, hw⟩, ?_⟩
  let S := Finset.univ.filter fun s => w s ≠ 0
  change S.card = _
  have hS : S.image Subtype.val = chamberSplits π := by
    ext t
    constructor
    · intro ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      by_contra h
      exact (Finset.mem_filter.mp hs).2 (by simp [w, h])
    · intro ht
      refine Finset.mem_image.mpr ⟨⟨t, chamberSplit_mem_index ht⟩, ?_, rfl⟩
      simp [S, w, ht]
  rw [← Finset.card_image_of_injective S Subtype.val_injective, hS, card_chamberSplits hm]

/-- The normalized link consists of the glued networks on `m + 1` labels whose internal
split weights sum to one; there are no pendant-edge weights in this sum.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.3, Proposition 5. -/
def normalizedLink (m : ℕ) : Set (Space m) := {x | ∑ s, coordinates x s = 1}

/-- With exactly three labels the normalized link is empty: no internal split can have
positive weight, let alone total weight one.

Sources: Derived here from Devadoss and Petti, *A Space of Phylogenetic Networks*,
(3.1) and the normalization in §3.3. -/
theorem normalizedLink_three : normalizedLink 2 = ∅ := by
  have : IsEmpty (Split 2) := Fintype.card_eq_zero_iff.mp (card_split (m := 2) (by decide))
  ext x
  simp [normalizedLink]

/-- With `m + 1` labels the origin is the glued network in which every internal split has
weight zero; the identity polygon labelling gives one representative.

Sources: Devadoss and Petti, *A Space of Phylogenetic Networks*, §3.2, Figure 8. -/
def origin (m : ℕ) : Space m :=
  Quotient.mk _ ⟨Equiv.refl _, ⟨0, fun _ => le_rfl, fun _ _ => rfl⟩⟩

/-- With exactly three labels every network is the origin, even before normalization.

Sources: Derived here from Devadoss and Petti, *A Space of Phylogenetic Networks*,
§3.2, (3.1) and Proposition 4. -/
theorem eq_origin_three (x : Space 2) : x = origin 2 := by
  have : IsEmpty (Split 2) := Fintype.card_eq_zero_iff.mp (card_split (m := 2) (by decide))
  exact (isClosedEmbedding_coordinates 2).injective (funext fun s => isEmptyElim s)

end CircularSplitNetwork
