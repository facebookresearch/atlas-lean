/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.SabidussiCosetGraph
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic

namespace SabidussiCosetGraphTest
open SimpleGraph Sabidussi Function

-- The natural S₃ action on K₃ is transitive but not regular. Its point
-- stabilizer is not normal, so group quotient multiplication is unavailable.
private abbrev K := (⊤ : SimpleGraph (Fin 3))
private def permAction : Equiv.Perm (Fin 3) →* (K ≃g K) where
  toFun σ := {toEquiv := σ, map_rel_iff' := by intro a b; exact σ.injective.ne_iff}
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl
private def H := stabilizer permAction 0
private theorem onto : Surjective (fun g => permAction g 0) :=
  fun v => ⟨Equiv.swap 0 v, Equiv.swap_apply_left (0 : Fin 3) v⟩
private theorem not_normal : ¬H.Normal := by
  intro normal; let k := Equiv.swap (1 : Fin 3) 2; let p := Equiv.swap (0 : Fin 3) 1
  have km : k ∈ H := (mem_stabilizer ..).mpr (by decide +kernel)
  have bad := (mem_stabilizer permAction 0 _).mp (normal.conj_mem k km p)
  exact (by decide +kernel : permAction (p * k * p⁻¹) 0 ≠ 0) bad
example : Nonempty (cosetGraph H (steps permAction 0) (steps_admissible permAction 0) ≃g K) :=
  ⟨cosetIso permAction 0 onto⟩
example : (cosetIso permAction 0 onto) (QuotientGroup.mk (Equiv.swap (0 : Fin 3) 2)) = 2 := by
  rw [cosetIso_mk]; exact Equiv.swap_apply_left (0 : Fin 3) 2
example : (steps permAction 0).ncard = 4 := by
  have eq : steps permAction 0 = {g : Equiv.Perm (Fin 3) | g 0 ≠ 0} := by ext g; exact ne_comm
  rw [eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]; decide +kernel
example : IsCayley K := by
  let S : Set (Multiplicative (Fin 3)) := {1}ᶜ
  refine ⟨Multiplicative (Fin 3), inferInstance, S, ?_⟩
  change Nonempty (mulCayley ({1}ᶜ : Set (Multiplicative (Fin 3))) ≃g K)
  rw [mulCayley_compl_singleton_one]; exact ⟨Iso.refl⟩
example : IsCayley (⊥ : SimpleGraph (Fin 3)) ∧ ¬(⊥ : SimpleGraph (Fin 3)).Connected := by
  constructor
  · refine ⟨Multiplicative (Fin 3), inferInstance, ∅, ?_⟩; rw [mulCayley_empty]; exact ⟨Iso.refl⟩
  · intro c
    have := c.preconnected (0 : Fin 3) 1
    exact (by decide : (0 : Fin 3) ≠ 1) (reachable_bot.mp this)

-- The Petersen graph: two disjoint 5-cycles with matching spokes. The outer
-- cycle has step 1; the inner one has step 2. Rotation and interchange give
-- vertex transitivity, so a coset model exists. Nevertheless it is not Cayley.
private abbrev P := Fin 5 × Bool
private def arc (x y : P) := (x.2 ≠ y.2 ∧ x.1 = y.1) ∨
  (x.2 = y.2 ∧ x.1 + (if x.2 then 2 else 1) = y.1)
private instance : DecidableRel arc := fun x y => by unfold arc; infer_instance
private def petersen := SimpleGraph.fromRel arc
private instance : DecidableRel petersen.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (arc x y ∨ arc y x)))
private def shift (a : Fin 5) (flip : Bool) (x : P) : P :=
  (a + (if flip then 2 * x.1 else x.1), xor x.2 flip)
private theorem petersen_transitive : petersen.IsVertexTransitive := by
  have perm : ∀ a t, Bijective (shift a t) := by
    unfold Bijective Injective Surjective; decide +kernel
  have aut : ∀ a t x y, petersen.Adj (shift a t x) (shift a t y) ↔ petersen.Adj x y := by
    decide +kernel
  have acts : ∀ x y, ∃ a t, shift a t x = y := by decide +kernel
  intro x y; obtain ⟨a, t, eq⟩ := acts x y
  exact ⟨{toEquiv := Equiv.ofBijective (shift a t) (perm a t), map_rel_iff' := aut a t _ _}, eq⟩

-- Pair up distinct vertices, recording a fixed-point-free involution. The
-- completeness argument is independent of the graph. No native evaluation.
private def pairings : ℕ → List P → List (List (P × P))
  | _, [] => [[]]
  | 0, _ :: _ => []
  | n + 1, x :: xs => xs.flatMap fun y => (pairings n (xs.erase y)).map ((x, y) :: ·)
private def partner : List (P × P) → P → P
  | [], v => v
  | (x, y) :: ps, v => if v = x then y else if v = y then x else partner ps v
private lemma complete {f : P → P} (inv : Involutive f) (free : ∀ v, f v ≠ v)
    (k : ℕ) (l : List P) (nd : l.Nodup) (closed : ∀ x ∈ l, f x ∈ l) (cap : l.length ≤ 2 * k) :
    ∃ ps ∈ pairings k l, ∀ x ∈ l, partner ps x = f x := by
  induction k generalizing l with
  | zero =>
    have empty : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l; exact ⟨[], by simp [pairings], by simp⟩
  | succ k ih =>
    cases l with
    | nil => exact ⟨[], by simp [pairings], by simp⟩
    | cons x xs =>
      let y := f x
      have ym : y ∈ xs := (List.mem_cons.mp (closed x List.mem_cons_self)).resolve_left (free x)
      have ext' (z : P) (zm : z ∈ xs.erase y) : z ∈ xs ∧ z ≠ y := by
        refine ⟨List.mem_of_mem_erase zm, ?_⟩
        intro eq; rw [nd.of_cons.erase_eq_filter] at zm
        have h := (List.mem_filter.mp zm).2; simp [eq] at h
      have remain (z : P) (zm : z ∈ xs.erase y) : f z ∈ xs.erase y := by
        obtain ⟨zs, ny⟩ := ext' z zm
        have nx : z ≠ x := fun e => nd.notMem (e ▸ zs)
        have fx : f z ≠ x := fun e => ny ((inv z).symm.trans (congrArg f e))
        have fy : f z ≠ y := fun e => nx (inv.injective e)
        exact (List.mem_erase_of_ne fy).mpr ((List.mem_cons.mp (closed z
          (List.mem_cons_of_mem _ zs))).resolve_left fx)
      have len := List.length_erase_of_mem ym; rw [List.length_cons] at cap
      obtain ⟨ps, pm, ok⟩ := ih (xs.erase y) (nd.of_cons.erase _) remain (by omega)
      refine ⟨(x, y) :: ps, List.mem_flatMap.mpr ⟨y, ym, List.mem_map.mpr ⟨ps, pm, rfl⟩⟩, ?_⟩
      intro z m; by_cases zx : z = x
      · subst z; simp [partner, y]
      by_cases zy : z = y
      · subst z; simp [partner, zx, y, inv x]
      · simp only [partner, zx, zy, ite_false]
        exact ok z ((List.mem_erase_of_ne zy).mpr ((List.mem_cons.mp m).resolve_left zx))
private def labels : List P := (List.finRange 5).flatMap fun i => [(i, false), (i, true)]
private def preserves (ps : List (P × P)) := decide (∀ x y : P, petersen.Adj x y → petersen.Adj
    (partner ps x) (partner ps y))
example : (pairings 5 labels).length = 945 := by decide +kernel
private theorem petersen_not_cayley : ¬IsCayley petersen := by
  intro model; have order : Nat.card P = 10 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  obtain ⟨f, inv, free⟩ := even_involution model (order ▸ (by decide : 2 ∣ 10))
  have all : ∀ v : P, v ∈ labels := by decide +kernel
  obtain ⟨ps, pm, agrees⟩ := complete inv free 5 labels (by decide +kernel) (fun x _ => all (f x))
    (by decide +kernel)
  have reject : (pairings 5 labels).all (fun q => !preserves q) = true := by decide +kernel
  have no := List.all_eq_true.mp reject ps pm
  have yes : preserves ps = true := by
    apply decide_eq_true
    intro x y xy; rw [agrees x (all x), agrees y (all y)]; exact f.map_adj_iff.mpr xy
  simp [yes] at no
example : petersen.IsVertexTransitive ∧ ¬IsCayley petersen :=
  ⟨petersen_transitive, petersen_not_cayley⟩

end SabidussiCosetGraphTest
