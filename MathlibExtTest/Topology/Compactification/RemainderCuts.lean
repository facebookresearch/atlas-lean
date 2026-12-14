/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Compactification.RealRemainder
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Instances.Nat
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Tactic

open Set Filter Topology TopologicalSpace Function RemainderCuts
open scoped unitInterval OnePoint

namespace RemainderCutsTest

local notation "η" => (stoneCechUnit : ℝ → StoneCech ℝ)
local notation "R" => ((range (stoneCechUnit : ℝ → StoneCech ℝ))ᶜ : Set (StoneCech ℝ))
local notation "P" => trace (Ici (0 : ℝ))

-- There really are Boolean operations, not just an unspecified cardinality match.
example {X : Type*} [TopologicalSpace X] [T35Space X] (A B : Set X)
    (b : IsCompact (frontier B)) : trace (A ∪ B) = trace A ∪ trace B ∧
      trace (A ∩ B) = trace A ∩ trace B ∧ trace Bᶜ = (trace B)ᶜ := by
  have union (S T : Set X) : trace (S ∪ T) = trace S ∪ trace T := by
    simp only [trace,image_union,closure_union,preimage_union]
  have mono {S T : Set X} (sub : S ⊆ T) : trace S ⊆ trace T :=
    preimage_mono (closure_mono (image_mono sub))
  have e : A = (A ∩ B) ∪ (A \ B) := by ext; grind
  refine ⟨union ..,subset_antisymm (subset_inter (mono inter_subset_left) (mono inter_subset_right))
    (fun p ⟨pa,pb⟩ ↦ ?_),((complementary B).2 b).2⟩
  have h := pa; rw [e,union] at h
  exact h.resolve_right (fun bad ↦ disjoint_left.mp ((complementary B).1.mp b) pb
    (mono (show A \ B ⊆ Bᶜ from fun _ h ↦ h.2) bad))

-- The cut representatives themselves are closed under the three Boolean operations.
example {X : Type*} [TopologicalSpace X] {A B : Set X} (a : IsCompact (frontier A))
    (b : IsCompact (frontier B)) : IsCompact (frontier (A ∪ B)) ∧ IsCompact (frontier (A ∩ B)) ∧
      IsCompact (frontier Aᶜ) := by
  have small {S : Set X} (h : frontier S ⊆ frontier A ∪ frontier B) :=
    (a.union b).of_isClosed_subset isClosed_frontier h
  exact ⟨small ((frontier_union_subset A B).trans (union_subset_union inter_subset_left inter_subset_right)),
    small ((frontier_inter_subset A B).trans (union_subset_union inter_subset_left inter_subset_right)),
    frontier_compl A ▸ a⟩

-- On the discrete natural numbers every subset is a cut. Equality is exactly equality
-- modulo a finite symmetric difference; neither representative need be finite.
example (A B : Set ℕ) : trace A = trace B ↔ ((A \ B) ∪ (B \ A)).Finite := by
  have cut (T : Set ℕ) : IsCompact (frontier T) := by simp
  rw [le_antisymm_iff]; change (trace A ⊆ trace B ∧ trace B ⊆ trace A) ↔ _
  rw [trace_le A B (cut B),trace_le B A (cut A),finite_union]
  simp [isCompact_iff_finite]

-- Both traces can individually be clopen without the frontier being compact.
-- Ordinary rationals and irrationals have *the same* full, nonempty remainder trace.
example : let Q := range ((↑) : ℚ → ℝ)
    trace Q = univ ∧ trace Qᶜ = univ ∧ ¬ IsCompact (frontier Q) := by
  dsimp only
  have full {S : Set ℝ} (d : Dense S) : trace S = univ := by
    have incl : range η ⊆ closure (η '' S) := by
      rintro _ ⟨x,rfl⟩; exact mem_closure_image continuous_stoneCechUnit.continuousAt (d x)
    have all := closure_minimal incl isClosed_closure; rw [denseRange_stoneCechUnit.closure_range] at all
    exact eq_univ_of_forall fun p ↦ all (mem_univ p.val)
  have q := full Rat.denseRange_cast
  have ir := full (S := (range ((↑) : ℚ → ℝ))ᶜ) dense_irrational
  refine ⟨q,ir,fun bad ↦ ?_⟩; have d := (complementary _).1.mp bad; rw [q,ir] at d
  obtain ⟨x,_⟩ := real_tails.1; exact disjoint_left.mp d (mem_univ x) (mem_univ x)

-- The positive component has at least two points. Separate the two cofinal closed
-- sequences n and n+1/2 by an interval-valued function, then extend it to βℝ.
example : ∃ p q : R, p ∈ P ∧ q ∈ P ∧ p ≠ q ∧ connectedComponent p = connectedComponent q := by
  let S := range ((↑) : ℕ → ℝ)
  let T := (Homeomorph.addRight (1/2 : ℝ)) '' S
  have sc : IsClosed S := Nat.isClosedEmbedding_coe_real.isClosed_range
  have tc : IsClosed T := (Homeomorph.addRight _).isClosedMap _ sc
  have dis : Disjoint S T := by
    apply disjoint_left.mpr; rintro _ ⟨m,rfl⟩ ⟨_,⟨n,rfl⟩,eq⟩
    change (n : ℝ) + 1/2 = m at eq; rcases le_or_gt m n with le | lt
    · linarith [show (m:ℝ) ≤ n by exact_mod_cast le]
    · linarith [show (n:ℝ)+1 ≤ m by exact_mod_cast lt]
  obtain ⟨g,z,o,b⟩ := exists_continuous_zero_one_of_isClosed sc tc dis
  let h (x : ℝ) : I := ⟨g x,b x⟩; have ch : Continuous h := g.continuous.subtype_mk _
  let G (p : StoneCech ℝ) := (stoneCechExtend ch p).val
  have cg : Continuous G := continuous_subtype_val.comp (continuous_stoneCechExtend ch)
  have non {D : Set ℝ} (nb : ¬ BddAbove D) : (trace D).Nonempty := by
    by_contra! empty; have ck := (trace_le D ∅ (by simp)).mp (by rw [empty]; exact empty_subset _)
    simp only [sdiff_empty] at ck; exact nb (ck.bddAbove.mono subset_closure)
  have sn : ¬ BddAbove S := by
    rintro ⟨u,hu⟩; obtain ⟨n,hn⟩ := exists_nat_gt u; exact hn.not_ge (hu (mem_range_self n))
  have tn : ¬ BddAbove T := by
    rintro ⟨u,hu⟩; obtain ⟨n,hn⟩ := exists_nat_gt u
    have le := hu (mem_image_of_mem _ (mem_range_self (f := ((↑) : ℕ → ℝ)) n))
    change (n : ℝ) + 1/2 ≤ u at le; linarith
  have side {D : Set ℝ} (sub : D ⊆ Ici 0) : trace D ⊆ P := preimage_mono (closure_mono (image_mono sub))
  obtain ⟨p,ps⟩ := non sn; obtain ⟨q,qt⟩ := non tn
  have pp := side (D := S) (fun _ ⟨n,e⟩ ↦ e ▸ (show (n:ℝ) ∈ Ici 0 from Nat.cast_nonneg _)) ps
  have qp := side (D := T) (fun _ ⟨_,⟨n,rfl⟩,e⟩ ↦ e ▸ (show 0 ≤ (n:ℝ)+1/2 by positivity)) qt
  have levels {D : Set ℝ} (v : ℝ) (eq : ∀ x ∈ D, g x = v) : closure (η '' D) ⊆ {x | G x = v} := by
    apply closure_minimal _ (isClosed_eq cg continuous_const); rintro _ ⟨x,hx,rfl⟩
    change (stoneCechExtend ch (η x)).val = _; rw [stoneCechExtend_stoneCechUnit]; exact eq x hx
  refine ⟨p,q,pp,qp,fun e ↦ ?_,((real_tails.2.2.1 p).1 pp).trans ((real_tails.2.2.1 q).1 qp).symm⟩
  have a : G p.val = 0 := levels (D := S) 0 (fun _ hx ↦ z hx) ps; have b' : G q.val = 1 := levels (D := T) 1 (fun _ hx ↦ o hx) qt
  rw [e] at a; linarith

-- In the one-point compactification both tails adhere to the *same* added point.
example : (∞ : OnePoint ℝ) ∈ closure (((↑) : ℝ → OnePoint ℝ) '' Ici 0) ∩
    closure (((↑) : ℝ → OnePoint ℝ) '' Iic 0) := by
  have hit {S : Set ℝ} (sc : IsClosed S) (nc : ¬ IsCompact S) :
      (∞ : OnePoint ℝ) ∈ closure (((↑) : ℝ → OnePoint ℝ) '' S) := by
    by_contra miss; apply nc
    have eq : closure (((↑) : ℝ → OnePoint ℝ) '' S) = ((↑) : ℝ → OnePoint ℝ) '' S := by
      apply subset_antisymm _ subset_closure; intro p hp; cases p with
      | infty => exact (miss hp).elim
      | coe x =>
        refine ⟨x,?_,rfl⟩
        have h := OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image S
        rw [sc.closure_eq] at h; exact h ▸ hp
    exact (OnePoint.isClosed_image_coe.mp (eq ▸ isClosed_closure)).2
  refine ⟨hit isClosed_Ici (fun h ↦ ?_),hit isClosed_Iic (fun h ↦ ?_)⟩
  · obtain ⟨u,hu⟩ := h.bddAbove; have le := hu (show max 0 u + 1 ∈ Ici (0:ℝ) from by change 0 ≤ _; linarith [le_max_left 0 u]); linarith [le_max_right 0 u]
  · obtain ⟨u,hu⟩ := h.bddBelow; have le := hu (show min 0 u - 1 ∈ Iic (0:ℝ) from by change _ ≤ 0; linarith [min_le_left 0 u]); linarith [min_le_right 0 u]

-- A proper involution exchanges the two tail labels, whereas a constant real map
-- has no restriction from the whole remainder to the remainder.
example : (∀ p : R, stoneCechExtend (g := fun x : ℝ ↦ η (-x))
      (continuous_stoneCechUnit.comp continuous_neg) p.val ∈ closure (η '' Ici 0) ↔ p ∉ P) ∧
    ¬ IsProperMap (fun _ : ℝ ↦ (0 : ℝ)) := by
  let f : C(ℝ, ℝ) := ⟨fun x ↦ -x, continuous_neg⟩
  have prop : IsProperMap f := (Homeomorph.neg ℝ).isClosedEmbedding.isProperMap
  have cut : IsCompact (frontier (Ici (0:ℝ))) := by simp
  have b := (pullback f prop _ cut).2
  have lo : f ⁻¹' Ici 0 = Iic 0 := by ext; simp [f]
  have eq : trace (Iic (0:ℝ)) = trace (Ici (0:ℝ))ᶜ := by
    apply subset_antisymm
    · rw [trace_le _ _ (by simp)]; apply (isCompact_singleton (x := (0:ℝ))).of_isClosed_subset isClosed_closure
      apply closure_minimal _ isClosed_singleton; intro x hx
      have h : x ≤ 0 := hx.1; have h' : ¬ ¬ 0 ≤ x := hx.2
      exact h.antisymm (not_not.mp h')
    · exact preimage_mono (closure_mono (image_mono (show (Ici (0:ℝ))ᶜ ⊆ Iic 0 from fun x h ↦ (lt_of_not_ge h).le)))
  rw [lo,eq,((complementary _).2 cut).2] at b
  refine ⟨fun p ↦ (Set.ext_iff.mp b p).symm,fun bad ↦ ?_⟩
  have k := bad.isCompact_preimage (isCompact_singleton (x := (0:ℝ)))
  have c : IsCompact (univ : Set ℝ) := by simpa using k
  exact not_bddAbove_univ c.bddAbove

end RemainderCutsTest
