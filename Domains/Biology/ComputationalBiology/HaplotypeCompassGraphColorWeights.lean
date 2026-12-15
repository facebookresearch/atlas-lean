/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorMatrix
public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphCost

/-! # Compass weights of coherent two-SNP constraints

Every fragment covers two distinct SNPs. All fragments covering a pair agree on its
phasing: equality for pairs containing the reference SNP and inequality otherwise.
The compass weight of a pair is therefore its number of covering fragments, with the
corresponding sign. The statement concerns the existing compass weight of the actual matrix.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

open Finset

private def rowConstraint (width : ℕ) (cs : List PhaseConstraint)
    (r : Fin (cs.map (constraintRow width)).length) : PhaseConstraint :=
  cs.get ⟨r.val, by simpa using r.isLt⟩

private def unitEntry (e : PhaseConstraint) (k : ℕ) : Option Bool :=
  if k = e.left then some false else
    if k = e.right then some (if e.same then false else true) else none

/-- The number of fragments whose recorded endpoints are `u,v`, in either order.
Multiplicity is counted, including repeated constraints. The definition also permits `u=v`;
the compass-weight theorems assume distinct SNPs. -/
def constraintPairCount (width : ℕ) (cs : List PhaseConstraint)
    (u v : Fin width) : ℕ :=
  #{r : Fin (cs.map (constraintRow width)).length |
    let e := cs.get ⟨r.val, by simpa using r.isLt⟩
    (e.left = u.val ∧ e.right = v.val) ∨ (e.left = v.val ∧ e.right = u.val)}

private theorem unit_contribution (e : PhaseConstraint) (u v : ℕ)
    (hne : e.left ≠ e.right) (hphase : e.same = decide (e.left = 0 ∨ e.right = 0))
    (huv : u ≠ v) :
    ((if unitEntry e u = some false ∧ unitEntry e v = some false then 1 else 0) +
        (if unitEntry e u = some true ∧ unitEntry e v = some true then 1 else 0) : ℤ) -
      ((if unitEntry e u = some false ∧ unitEntry e v = some true then 1 else 0) +
        (if unitEntry e u = some true ∧ unitEntry e v = some false then 1 else 0)) =
      if (e.left = u ∧ e.right = v) ∨ (e.left = v ∧ e.right = u) then
        (if u = 0 ∨ v = 0 then 1 else -1) else 0 := by
  cases heSame : e.same <;>
    by_cases href : u = 0 ∨ v = 0 <;>
    by_cases huL : u = e.left <;> by_cases huR : u = e.right <;>
    by_cases hvL : v = e.left <;> by_cases hvR : v = e.right <;>
    simp_all [unitEntry] <;> omega

-- The actual compass weight is the signed multiplicity of the covering constraints.
theorem weight_constraintMatrix (width : ℕ) (cs : List PhaseConstraint)
    (hcs : ∀ e ∈ cs, e.left ≠ e.right ∧ e.same = decide (e.left = 0 ∨ e.right = 0))
    (u v : Fin width) (huv : u ≠ v) :
    weight (constraintMatrix width cs) u v =
      if u.val = 0 ∨ v.val = 0 then (constraintPairCount width cs u v : ℤ)
      else -(constraintPairCount width cs u v : ℤ) := by
  let M := constraintMatrix width cs
  have hp (a b : Bool) : (pairCount M u v a b : ℤ) =
      ∑ r : Fin (cs.map (constraintRow width)).length,
        if M r u = some a ∧ M r v = some b then 1 else 0 := by
    simp only [pairCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero, Nat.cast_one]
  have hc (r : Fin (cs.map (constraintRow width)).length) :
      ((if M r u = some false ∧ M r v = some false then 1 else 0) +
        (if M r u = some true ∧ M r v = some true then 1 else 0) : ℤ) -
      ((if M r u = some false ∧ M r v = some true then 1 else 0) +
        (if M r u = some true ∧ M r v = some false then 1 else 0)) =
      if (rowConstraint width cs r).left = u.val ∧
          (rowConstraint width cs r).right = v.val ∨
        (rowConstraint width cs r).left = v.val ∧
          (rowConstraint width cs r).right = u.val then
        (if u.val = 0 ∨ v.val = 0 then 1 else -1) else 0 := by
    have hr : rowConstraint width cs r ∈ cs := List.get_mem _ _
    obtain ⟨hne, hphase⟩ := hcs _ hr
    have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
    exact unit_contribution (rowConstraint width cs r) u.val v.val hne hphase huv'
  rw [weight, hp false false, hp true true, hp false true, hp true false]
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  rw [sum_congr rfl fun r _ => hc r]
  have hcount : (constraintPairCount width cs u v : ℤ) =
      ∑ r : Fin (cs.map (constraintRow width)).length,
        if (rowConstraint width cs r).left = u.val ∧
          (rowConstraint width cs r).right = v.val ∨
        (rowConstraint width cs r).left = v.val ∧
          (rowConstraint width cs r).right = u.val then 1 else 0 := by
    simp only [constraintPairCount, rowConstraint, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_zero, Nat.cast_one]
    rfl
  by_cases href : u.val = 0 ∨ v.val = 0
  · simp only [href, ite_true]
    exact hcount.symm
  · simp only [href, ite_false]
    rw [hcount, ← sum_neg_distrib]
    apply sum_congr rfl
    intro r _
    split_ifs <;> simp

-- Two covered sites are exactly the two recorded endpoints of a constraint.
private theorem unitEntry_ne_none (e : PhaseConstraint) (k : ℕ) :
    unitEntry e k ≠ none ↔ k = e.left ∨ k = e.right := by
  unfold unitEntry
  split_ifs <;> simp_all

-- Every compass adjacency has at least one covering constraint fragment.
theorem constraintPairCount_pos_of_adj (width : ℕ) (cs : List PhaseConstraint)
    (u v : Fin width) (hadj : (compassGraph (constraintMatrix width cs)).Adj u v) :
    0 < constraintPairCount width cs u v := by
  obtain ⟨huv, r, hru, hrv⟩ := hadj
  let e := rowConstraint width cs r
  have hu : u.val = e.left ∨ u.val = e.right :=
    (unitEntry_ne_none e u.val).mp (by exact hru)
  have hv : v.val = e.left ∨ v.val = e.right :=
    (unitEntry_ne_none e v.val).mp (by exact hrv)
  have huv' : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have hp : (e.left = u.val ∧ e.right = v.val) ∨
      (e.left = v.val ∧ e.right = u.val) := by
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact False.elim (huv' (hu.trans hv.symm))
    · exact Or.inl ⟨hu.symm, hv.symm⟩
    · exact Or.inr ⟨hv.symm, hu.symm⟩
    · exact False.elim (huv' (hu.trans hv.symm))
  unfold constraintPairCount
  apply Finset.card_pos.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
  exact hp

-- Coherent constraint fragments cannot cancel the weight of an actual compass edge.
theorem weight_constraintMatrix_ne_zero (width : ℕ) (cs : List PhaseConstraint)
    (hcs : ∀ e ∈ cs, e.left ≠ e.right ∧ e.same = decide (e.left = 0 ∨ e.right = 0))
    (u v : Fin width) (hadj : (compassGraph (constraintMatrix width cs)).Adj u v) :
    weight (constraintMatrix width cs) u v ≠ 0 := by
  have hn : constraintPairCount width cs u v ≠ 0 :=
    Nat.ne_of_gt (constraintPairCount_pos_of_adj width cs u v hadj)
  have hn' : (constraintPairCount width cs u v : ℤ) ≠ 0 := fun h => hn (Int.ofNat.inj h)
  rw [weight_constraintMatrix width cs hcs u v hadj.1]
  split_ifs
  · exact hn'
  · exact neg_ne_zero.mpr hn'

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget
