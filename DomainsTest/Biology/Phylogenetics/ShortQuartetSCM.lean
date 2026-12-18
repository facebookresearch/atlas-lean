/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.ShortQuartetSCM
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Tests for exact strict consensus merger recovery

Merge two overlapping pairs into a three-leaf tree, in both orders. Also evaluate the split
coordinates of a merge in which both inputs contribute a graft to the common backbone.
-/

namespace ShortQuartetSCMTest

open SimpleGraph
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ShortQuartetSCMWanted

private noncomputable def tripod : UnrootedBinaryTree (Fin 3) where
  V := Fin 4
  G := starGraph 0
  isTree := isTree_starGraph 0
  label := Equiv.ofBijective
    (fun a : Fin 3 => ⟨a.succ,
      (by decide : ∀ b : Fin 3, (starGraph (0 : Fin 4)).degree b.succ = 1) a⟩)
    ⟨by decide, by decide⟩
  degree_eq_three := by decide

private noncomputable def pairTree (β : Type) [Fintype β] (h : Fintype.card β = 2) :
    UnrootedBinaryTree β where
  V := Fin 2
  G := starGraph 0
  isTree := isTree_starGraph 0
  label := (Fintype.equivFinOfCardEq h).trans
    (Equiv.subtypeUnivEquiv (by decide : ∀ v : Fin 2, (starGraph (0 : Fin 2)).degree v = 1)).symm
  degree_eq_three := by decide

private theorem singleton_split {β : Type} [Fintype β] [DecidableEq β]
    (T : UnrootedBinaryTree β) (x : β) : {x} ∈ edgeSplits T := by
  rw [← splitSet_eq_edgeSplits T x, splitSet]
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨Finset.univ.erase x, (isBinaryHierarchy_clusterSet T x).1, by
    ext y
    simp⟩

private theorem pair_splits {β : Type} [Fintype β] [DecidableEq β] (T : UnrootedBinaryTree β)
    (h : Fintype.card β = 2) (a : β) :
    edgeSplits T = Finset.univ.image (fun x => {x}) := by
  let U : Finset β := Finset.univ.erase a
  have hU : U.card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, h]
  have hc := isBinaryHierarchy_clusterSet T a
  have he : clusterSet T a = {U} := by
    ext C
    rw [Finset.mem_singleton]
    exact ⟨fun hC => Finset.eq_of_subset_of_card_le (hc.2.1 C hC).2
      (hU ▸ (hc.2.1 C hC).1.card_pos), fun hC => hC.symm ▸ hc.1⟩
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hU
  have hcomp : ({b} : Finset β)ᶜ = {a} := by
    rw [← hb]
    ext x
    simp [U]
  have hAll : (Finset.univ : Finset β) = {a, b} := by
    rw [← hb]
    exact (Finset.insert_erase (Finset.mem_univ a)).symm
  rw [← splitSet_eq_edgeSplits T a, splitSet, he, hb, Finset.image_singleton, hcomp, hAll]
  ext C
  simp [or_comm]

private theorem restriction_to_pair {β : Type} [Fintype β] [DecidableEq β]
    (T : UnrootedBinaryTree β) (P : Finset β) (hP : P.card = 2) :
    restrictSplits P (edgeSplits T) = P.image (fun x => {x}) := by
  ext C
  constructor
  · intro hC
    obtain ⟨hi, hn, hp⟩ := Finset.mem_filter.mp hC
    obtain ⟨D, _, rfl⟩ := Finset.mem_image.mp hi
    have hlt := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, hp⟩)
    have hpos := hn.card_pos
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (D ∩ P).card = 1 by omega)
    exact Finset.mem_image.mpr
      ⟨a, Finset.inter_subset_right (ha.symm ▸ Finset.mem_singleton_self _), ha.symm⟩
  · intro hC
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨{a}, singleton_split T a,
      Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)⟩,
      Finset.singleton_nonempty a, ?_⟩
    intro he
    rw [← he, Finset.card_singleton] at hP
    omega

private def pairTaxa (i : Bool) : Finset (Fin 3) := {0, if i then 1 else 2}

private def privateTaxa (i : Bool) : Finset (Fin 3) := {if i then 1 else 2}

private noncomputable def pairSources (i : Bool) : UnrootedBinaryTree {a // a ∈ pairTaxa i} :=
  pairTree _ ((by decide : ∀ j : Bool, Fintype.card {a // a ∈ pairTaxa j} = 2) i)

private theorem pairSources_correct (i : Bool) :
    (sourceTopology (pairTaxa i) (pairSources i)).sides =
      restrictSplits (pairTaxa i) (edgeSplits tripod) := by
  have hc : Fintype.card {a // a ∈ pairTaxa i} = 2 :=
    (by decide : ∀ j : Bool, Fintype.card {a // a ∈ pairTaxa j} = 2) i
  have hc' : (pairTaxa i).card = 2 := (by decide : ∀ j : Bool, (pairTaxa j).card = 2) i
  let a : {x // x ∈ pairTaxa i} := ⟨0, by simp [pairTaxa]⟩
  rw [restriction_to_pair tripod _ hc']
  change ((edgeSplits (pairSources i)).image (fun C => C.image Subtype.val)) = _
  rw [pair_splits (pairSources i) hc a, Finset.image_image]
  ext C
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    Finset.image_singleton]
  exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩, fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩

private theorem tripod_coverage (q : Fin 4 → Fin 3)
    (h : IsShortQuartet tripod (fun _ => 1) q) : ∃ i : Bool, ∀ j, q j ∈ pairTaxa i := by
  obtain ⟨u, v, _, _, _, _, huv, hu, hv, _⟩ := h
  have hno : ∀ a b : Fin 4, (starGraph (0 : Fin 4)).Adj a b →
      (starGraph (0 : Fin 4)).degree a = 3 → (starGraph (0 : Fin 4)).degree b ≠ 3 := by decide
  exact (hno u v huv hu hv).elim

private def order (i : Bool) : MergePlan Bool :=
  .merge (.source i) (.source (!i))

example (i : Bool) :
    ∃ R : UnrootedBinaryTree (Fin 3),
      ((order i).run (fun j => sourceTopology (pairTaxa j) (pairSources j))).sides =
        edgeSplits R ∧ R.Iso tripod ∧ rfDist 0 R tripod = 0 ∧ rfDist 2 R tripod = 0 := by
  have hp : (order i).sources = Finset.univ.val :=
    (by decide : ∀ j : Bool, (order j).sources = Finset.univ.val) i
  obtain ⟨R, hs, hi, hr⟩ := scm_exact_of_shortQuartet_coverage (Fin 3) Bool tripod
    (fun _ => 1) (fun _ _ => zero_lt_one) pairTaxa privateTaxa {0} pairSources
    (by decide) (by decide) (by decide) pairSources_correct tripod_coverage (order i) hp
  exact ⟨R, hs, hi, hr 0, hr 2⟩

private def core : Finset (Fin 5) := {0, 1, 2}

private def leftQuartet : SplitTopology (Fin 5) :=
  let S : Finset (Fin 5) := {0, 1, 2, 3}
  ⟨S, completeSides S (S.image (fun a => {a}) ∪ {{0, 3}})⟩

private def rightQuartet : SplitTopology (Fin 5) :=
  let S : Finset (Fin 5) := {0, 1, 2, 4}
  ⟨S, completeSides S (S.image (fun a => {a}) ∪ {{1, 4}})⟩

example : mergeEdge leftQuartet rightQuartet core {0} = {{0}, {0, 3}} ∧
    mergeEdge leftQuartet rightQuartet core {1} = {{1}, {1, 4}} := by
  decide

private def expectedFive : Finset (Finset (Fin 5)) :=
  completeSides Finset.univ (Finset.univ.image (fun a => {a}) ∪ {{0, 3}, {1, 4}})

private def fiveSources (i : Bool) : SplitTopology (Fin 5) :=
  if i then rightQuartet else leftQuartet

private def fiveTaxa (i : Bool) : Finset (Fin 5) := (fiveSources i).taxa

private theorem five_run (i : Bool) : ((order i).run fiveSources).sides = expectedFive := by
  cases i <;> decide

-- Each source contributes a private leaf on a different edge of the three-leaf backbone.
-- Given coverage, either order recovers these five-leaf splits with zero distance.
example (T : UnrootedBinaryTree (Fin 5)) (w : Sym2 T.V → ℝ)
    (hw : ∀ e ∈ T.G.edgeSet, 0 < w e)
    (t : (i : Bool) → UnrootedBinaryTree {a // a ∈ fiveTaxa i})
    (hTarget : edgeSplits T = expectedFive)
    (hSources : ∀ i, sourceTopology (fiveTaxa i) (t i) = fiveSources i)
    (hCoverage : ∀ a : Fin 4 → Fin 5, IsShortQuartet T w a → ∃ i, ∀ j, a j ∈ fiveTaxa i)
    (i : Bool) : ∃ R : UnrootedBinaryTree (Fin 5),
      edgeSplits R = expectedFive ∧ R.Iso T ∧ ∀ a, rfDist a R T = 0 := by
  have hCorrect (j : Bool) : (sourceTopology (fiveTaxa j) (t j)).sides =
      restrictSplits (fiveTaxa j) (edgeSplits T) := by
    rw [hSources, hTarget]
    cases j <;> decide
  have hp : (order i).sources = Finset.univ.val :=
    (by decide : ∀ j : Bool, (order j).sources = Finset.univ.val) i
  obtain ⟨R, hs, hi, hr⟩ := scm_exact_of_shortQuartet_coverage (Fin 5) Bool T w hw fiveTaxa
    (fun j => {if j then 4 else 3}) core t
    (by decide) (by decide) (by decide) hCorrect hCoverage (order i) hp
  simp only [hSources] at hs
  exact ⟨R, hs.symm.trans (five_run i), hi, hr⟩

end ShortQuartetSCMTest
