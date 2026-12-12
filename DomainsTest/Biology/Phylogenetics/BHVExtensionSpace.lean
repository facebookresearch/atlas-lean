/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.BHVExtensionSpace
import Mathlib.Tactic.NormNum

/-! # Pruning a quartet to a three-leaf tree -/

open Phylogenetics.BHV

private def keepThree : Fin 3 ↪ Fin 4 :=
  ⟨Fin.castSucc, fun _ _ h => Fin.ext (congrArg (fun i : Fin 4 => i.val) h)⟩

private def newLeaf : EdgeSplit 3 := ⟨{3}, by decide⟩
private def oldLeaf : EdgeSplit 3 := ⟨{1}, by decide⟩
private def cherry : EdgeSplit 3 := ⟨{1, 3}, by decide⟩
private def keptLeaf : EdgeSplit 2 := ⟨{1}, by decide⟩

-- The discarded pendant split has an all-zero column, not a column with one nonzero entry.
example : splitProjection keepThree newLeaf = none := by decide

example (p : EdgeSplit 2) :
    Matrix.partialIncidence (splitProjection keepThree) ℕ p newLeaf = 0 := by
  have h : splitProjection keepThree newLeaf = none := by decide
  simp [Matrix.partialIncidence, h]

-- The two edges on either side of the point of grafting project to the same retained edge.
example : splitProjection keepThree oldLeaf = some keptLeaf ∧
    splitProjection keepThree cherry = some keptLeaf := by decide

-- A different choice of distinguished retained leaf must reorient the surviving partition.
private def skipZero : Fin 3 ↪ Fin 4 :=
  ⟨Fin.succ, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

example : splitProjection skipZero oldLeaf = some (⟨{1, 2}, by decide⟩ : EdgeSplit 2) := by decide

open scoped NNReal
open Cslib.Bioinformatics.Phylogenetics.Splits

-- All five coordinates of a resolved quartet are actual splits. Two grafts on the same edge
-- differ only in the length of the new pendant edge and therefore give the same tripod.
private def edgeList : Finset (EdgeSplit 3) :=
  {oldLeaf, newLeaf, cherry, ⟨{2}, by decide⟩, ⟨{1, 2, 3}, by decide⟩}

private theorem quartet_compatible : ∀ a ∈ edgeList, ∀ b ∈ edgeList, Compatible a.val b.val := by
  unfold Compatible
  decide

private noncomputable def graft (t : ℝ≥0) : WeightedTree 3 := by
  let w (q : EdgeSplit 3) := if q ∈ edgeList then (if q = newLeaf then t else 1) else 0
  have hm {q} (hq : 0 < w q) : q ∈ edgeList := by by_contra h; simp [w, h] at hq
  exact ⟨w, fun a b ha hb => quartet_compatible a (hm ha) b (hm hb)⟩

private theorem same_pruning (t u : ℝ≥0) : restrictTree keepThree (graft t) =
    restrictTree keepThree (graft u) := by
  apply Subtype.ext
  funext p
  simp only [restrictTree, Matrix.partialIncidence_mulVec_apply]
  apply Finset.sum_congr rfl
  intro q hq
  have hne : q ≠ newLeaf := by
    rintro rfl
    have h : splitProjection keepThree newLeaf = none := by decide
    simpa [h] using (Finset.mem_filter.mp hq).2
  simp [graft, hne]

example : extensionEDist (Function.Embedding.refl _) keepThree (graft 1)
      (restrictTree keepThree (graft 1)) + extensionEDist keepThree (Function.Embedding.refl _)
        (restrictTree keepThree (graft 1)) (graft 2) <
      extensionEDist (Function.Embedding.refl _) (Function.Embedding.refl _)
        (graft 1) (graft 2) := by
  apply extensionEDist_triangle_failure _ rfl (same_pruning 2 1)
  intro h
  have hv := congrArg (fun x : WeightedTree 3 => x.val newLeaf) h
  have hm : newLeaf ∈ edgeList := by decide
  norm_num [graft, hm] at hv

-- Each of the three binary quartet orthants meets the fiber in its interior, not just on a
-- shared face. In every case the internal edge and the retained pendant edge it subdivides
-- get length one; the other retained pendant edges get length two.
private def quartetInteriors : Finset (EdgeSplit 3) :=
  {⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{2, 3}, by decide⟩}

private def quartetPendants : Finset (EdgeSplit 3) :=
  {oldLeaf, ⟨{2}, by decide⟩, newLeaf, ⟨{1, 2, 3}, by decide⟩}

private def graftWeight (c q : EdgeSplit 3) : ℕ :=
  if q = c then 1 else if q ∈ quartetPendants then
    (if splitProjection keepThree q = splitProjection keepThree c then 1 else 2) else 0

private def tripod222 : WeightedTree 2 := ⟨fun _ => 2, by
  have hc : ∀ a b : EdgeSplit 2, Compatible a.val b.val := by unfold Compatible; decide
  exact fun a b _ _ => hc a b⟩

example : quartetInteriors.card = 3 ∧ ∀ c ∈ quartetInteriors, (insert c quartetPendants).card = 5 :=
  by decide

example : ∀ c ∈ quartetInteriors, ∃ x : WeightedTree 3,
    (∀ q, 0 < x.val q ↔ q ∈ insert c quartetPendants) ∧ restrictTree keepThree x = tripod222 := by
  have support : ∀ c ∈ quartetInteriors, ∀ q, 0 < graftWeight c q ↔
      q ∈ insert c quartetPendants := by decide
  have compat : ∀ c ∈ quartetInteriors, ∀ a ∈ insert c quartetPendants,
      ∀ b ∈ insert c quartetPendants, Compatible a.val b.val := by unfold Compatible; decide
  have rows : ∀ c ∈ quartetInteriors, ∀ p : EdgeSplit 2,
      ∑ q ∈ Finset.univ.filter (fun q => splitProjection keepThree q = some p), graftWeight c q =
        2 := by decide
  intro c hc
  have hs (q) : 0 < (graftWeight c q : ℝ≥0) ↔ q ∈ insert c quartetPendants := by
    exact_mod_cast support c hc q
  let x : WeightedTree 3 := ⟨fun q => (graftWeight c q : ℝ≥0), fun a b ha hb =>
    compat c hc a ((hs a).mp ha) b ((hs b).mp hb)⟩
  refine ⟨x, hs, Subtype.ext (funext fun p => ?_)⟩
  change (Matrix.partialIncidence (splitProjection keepThree) ℝ≥0).mulVec x.val p = 2
  rw [Matrix.partialIncidence_mulVec_apply]
  dsimp only [x]
  exact_mod_cast rows c hc p
