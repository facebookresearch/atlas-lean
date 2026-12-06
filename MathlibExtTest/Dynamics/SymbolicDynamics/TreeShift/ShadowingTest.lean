/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.SymbolicDynamics.TreeShift.Shadowing
import Mathlib.Tactic.NormNum.Pow

/-! Tests for finite pseudo-orbit tracing on configurations over a free monoid. -/

open Set
open SymbolicDynamics.FullShift
open SymbolicDynamics.FullShift.TreeShift

private def full : MulSubshift ℕ (FreeMonoid (Fin 1)) :=
  mulFullShift ℕ (FreeMonoid (Fin 1))

private theorem full_noIsolatedPoints : NoIsolatedPoints full.carrier := by
  classical
  intro t n
  let w := FreeMonoid.ofList (List.replicate n (0 : Fin 1))
  let s : FreeMonoid (Fin 1) → ℕ := fun u => if u = w then t.val u + 1 else t.val u
  refine ⟨⟨s, Set.mem_univ s⟩, ?_, ?_⟩
  · intro h
    have hw := congrFun (congrArg Subtype.val h) w
    simp [s] at hw
  · intro u hu
    change s (FreeMonoid.ofList u) = t.val (FreeMonoid.ofList u)
    have hne : FreeMonoid.ofList u ≠ w := by
      intro he
      have hl := congrArg (fun v : FreeMonoid (Fin 1) => v.toList.length) he
      have hu' : u.length = n := by simpa [w] using hl
      exact (Nat.ne_of_lt hu) hu'
    simp [s, hne]

private def constantOrbit (N : ℕ) (a : ℕ) :
    {w : List (Fin 1) // w.length < N} → full.carrier :=
  fun _ => ⟨fun _ => a, Set.mem_univ _⟩

private theorem unary_full_shift_traces_root (hstable : TopologicallyStable full.carrier) :
    ∃ t : full.carrier, FiniteTracing full.carrier 1 2 (constantOrbit 2 7) t ∧ t.val 1 = 7 := by
  have hperfect := (noIsolatedPoints_iff_perfectSpace full.carrier).1 full_noIsolatedPoints
  obtain ⟨n, _, htrace⟩ := full.finitePseudoOrbitTracing_of_topologicallyStable hstable hperfect
    1 (by decide)
  have hT : FinitePseudoOrbit full.carrier n 2 (constantOrbit 2 7) := by
    intro w hw i u hu
    rfl
  obtain ⟨t, ht⟩ := htrace 2 (by decide) (constantOrbit 2 7) hT
  exact ⟨t, ht, ht [] (by decide) [] (by decide)⟩

private theorem unary_full_shift_isTreeShift : IsTreeShift full.carrier :=
  (isTreeShift_iff full.carrier).2 ⟨full.isClosed, (forall_mapsTo_mulShift_iff full.carrier).2
    (fun i => full.mapsTo (FreeMonoid.of i))⟩

private theorem unary_full_shift_treeClosed : TreeClosed full.carrier :=
  (treeClosed_iff_isClosed full.carrier).2 full.isClosed

private theorem identity_treeContinuous : TreeContinuous full.carrier id :=
  (treeContinuous_iff_continuous full.carrier id).2 continuous_id

private def zeros : FreeMonoid (Fin 1) → ℕ := fun _ => 0
private def ones : FreeMonoid (Fin 1) → ℕ := fun _ => 1

private theorem self_distance_zero : prefixDist zeros zeros = 0 :=
  prefixDist_self zeros

private theorem distance_nonnegative : 0 ≤ prefixDist zeros ones :=
  prefixDist_nonneg zeros ones

private theorem distinct_trees_have_ne_zero_distance : prefixDist zeros ones ≠ 0 := by
  intro h
  have heq := (prefixDist_eq_zero_iff zeros ones).1 h
  exact Nat.zero_ne_one (congrFun heq 1)

-- Depth zero imposes no label agreement. Depth one includes the root.
private theorem depth_zero_distance_le : prefixDist zeros ones ≤ (2 : ℝ) ^ (-(0 : ℤ) - 1) :=
  (prefixDist_le_iff 0 zeros ones).2 fun _w hw => (Nat.not_lt_zero _ hw).elim

private theorem depth_zero_distance_lt : prefixDist zeros ones < 1 := by
  simpa using prefixDist_lt_invpow 0 zeros ones (fun _w hw => (Nat.not_lt_zero _ hw).elim)

private theorem root_disagreement_distance : ¬ prefixDist ones zeros < (2 : ℝ) ^ (-(1 : ℤ)) := by
  rw [prefixDist_symm ones zeros]
  intro h
  have hroot := prefixClose_of_prefixDist_lt 1 zeros ones h [] (by decide)
  exact Nat.zero_ne_one hroot

-- At order one there is no transition. At order two the root-to-child mismatch is detected.
private def depthOrbit (N : ℕ) : {w : List (Fin 1) // w.length < N} → full.carrier :=
  fun w => ⟨fun _ => w.val.length, Set.mem_univ _⟩

private theorem order_one_pseudoOrbit : FinitePseudoOrbit full.carrier 1 1 (depthOrbit 1) := by
  intro w hw
  exact (Nat.not_lt_zero _ hw).elim

private theorem order_two_bad_pseudoOrbit : ¬ FinitePseudoOrbit full.carrier 1 2 (depthOrbit 2) := by
  intro h
  exact Nat.zero_ne_one (h [] (by decide) 0 [] (by decide))

-- The singleton carrier fails the no-isolated-points hypothesis.
private theorem singleton_has_isolated_point : ¬ NoIsolatedPoints ({zeros} : Set (FreeMonoid (Fin 1) → ℕ)) := by
  intro h
  obtain ⟨s, hs, _⟩ := h ⟨zeros, by simp⟩ 0
  exact hs (Subtype.ext (Set.mem_singleton_iff.mp s.property))

private theorem empty_stable : TopologicallyStable (∅ : Set (FreeMonoid (Fin 1) → ℕ)) := by
  intro ε hε
  refine ⟨1, zero_lt_one, fun _ _ _ => ⟨id, ?_, ?_, ?_⟩⟩
  · exact fun t => t.property.elim
  · exact fun t => t.property.elim
  · exact fun _ t => t.property.elim

private theorem empty_has_tracing : FinitePseudoOrbitTracing (∅ : Set (FreeMonoid (Fin 1) → ℕ)) := by
  have hX : IsTreeShift (∅ : Set (FreeMonoid (Fin 1) → ℕ)) :=
    (isTreeShift_iff _).2 ⟨isClosed_empty, fun _ _ hx => hx.elim⟩
  exact finitePseudoOrbitTracing_of_topologicallyStable _ hX empty_stable (fun t => t.property.elim)

-- Trees that agree at the root but differ at the single child word have distance 1/4.
private def childDiff : FreeMonoid (Fin 1) → ℕ := fun w => if w.toList = [0] then 1 else 0

private theorem childDiff_agrees_below_one : PrefixClose 1 zeros childDiff := by
  intro w hw
  have hw0 : w = [] := List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hw)
  subst hw0
  rfl

private theorem childDiff_disagrees_at_one : ¬ PrefixClose 2 zeros childDiff := by
  intro h
  have h2 := h [0] (by decide)
  simp [zeros, childDiff] at h2

private theorem child_difference_distance : prefixDist zeros childDiff = 1 / 4 := by
  have hle : prefixDist zeros childDiff ≤ 1 / 4 := by
    have h := (prefixDist_le_iff 1 zeros childDiff).2 childDiff_agrees_below_one
    have h4 : (2 : ℝ) ^ (-((1 : ℕ) : ℤ) - 1) = 1 / 4 := by norm_num
    rwa [h4] at h
  have hge : 1 / 4 ≤ prefixDist zeros childDiff := by
    by_contra hlt
    have hlt : prefixDist zeros childDiff < 1 / 4 := lt_of_not_ge hlt
    have hlt2 : prefixDist zeros childDiff < (2 : ℝ) ^ (-(2 : ℤ)) := by
      have h4 : (2 : ℝ) ^ (-(2 : ℤ)) = 1 / 4 := by norm_num
      rw [h4]
      exact hlt
    exact childDiff_disagrees_at_one (prefixClose_of_prefixDist_lt 2 zeros childDiff hlt2)
  exact le_antisymm hle hge
