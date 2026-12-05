/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.NetworkHistory
import Mathlib.Tactic.FinCases

/-! # Tests for valid network histories and blocking loops -/

namespace Domains.Biology.ComputationalBiology.NetworkHistory.Tests

open Relation

/-! ### A tree with a duplication below the root

Node `0` duplicates into `1` and `2`, and node `1` into `3` and `4`; the leaves `2`, `3` and `4`
are Present. -/

private def par : Fin 5 → Option (Fin 5)
  | 1 | 2 => some 0
  | 3 | 4 => some 1
  | _ => none

private def depth : Fin 5 → ℕ
  | 0 => 0
  | 1 | 2 => 1
  | _ => 2

private theorem depth_lt {x y : Fin 5} (h : par y = some x) : depth x < depth y := by
  fin_cases x <;> fin_cases y <;> simp_all [par, depth]

private def tree : DuplicationForest (Fin 5) where
  parent := par
  wellFounded := Subrelation.wf (r := InvImage (· < ·) depth) (fun h => depth_lt h)
    (InvImage.wf depth Nat.lt_wfRel.wf)
  two_children := by
    rintro u ⟨v, hv⟩
    fin_cases u
    · exact ⟨1, 2, by decide, by decide⟩
    · exact ⟨3, 4, by decide, by decide⟩
    all_goals fin_cases v <;> simp [par] at hv
  present := {2, 3, 4}
  present_isLeaf := by
    intro u hu v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> fin_cases v <;> simp [par]
  finite := inferInstance

/-- Ancestors have smaller depth. -/
private theorem depth_le {a b : Fin 5} (h : ReflTransGen (fun x y => par y = some x) a b) :
    depth a ≤ depth b ∧ (depth a = depth b → a = b) := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ => rfl⟩
  | tail _ hbc ih =>
    have := depth_lt hbc
    exact ⟨by omega, fun h => by omega⟩

/-- The flip edges `{1, 2}` and `{3, 2}`. -/
private def flips₂ : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(1, 2), s(3, 2)}

private def history₂ : History (Fin 5) where
  toDuplicationForest := tree
  flips := flips₂
  flips_nontree := by
    intro u v h
    simp only [flips₂, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    obtain ⟨h | h, -⟩ := h <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [tree, par]

private theorem edgeSet_flips₂ : flips₂.edgeSet = {s(1, 2), s(3, 2)} := by
  rw [flips₂, SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · rintro (rfl | rfl) <;> simp

/-- The interaction rule counts flip edges with parity: two flip edges join the paths from `3`
and from `2` to the root, so the Present leaves `3` and `2` do not interact, while one flip edge
joins the paths from `4` and from `2`, so `4` and `2` interact. -/
example : ¬ history₂.graph.Adj ⟨3, by simp [history₂, tree]⟩ ⟨2, by simp [history₂, tree]⟩ ∧
    history₂.graph.Adj ⟨4, by simp [history₂, tree]⟩ ⟨2, by simp [history₂, tree]⟩ := by
  have h₃ : {e | e ∈ history₂.flips.edgeSet ∧ ∃ a b,
      ReflTransGen (fun x y => history₂.parent y = some x) a 3 ∧
      ReflTransGen (fun x y => history₂.parent y = some x) b 2 ∧ e = s(a, b)} =
      {s(1, 2), s(3, 2)} := by
    ext e
    simp only [history₂, edgeSet_flips₂, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · exact fun h => h.1
    · rintro (rfl | rfl)
      · exact ⟨.inl rfl, 1, 2, .single (by rfl), .refl, rfl⟩
      · exact ⟨.inr rfl, 3, 2, .refl, .refl, rfl⟩
  have h₄ : {e | e ∈ history₂.flips.edgeSet ∧ ∃ a b,
      ReflTransGen (fun x y => history₂.parent y = some x) a 4 ∧
      ReflTransGen (fun x y => history₂.parent y = some x) b 2 ∧ e = s(a, b)} =
      {s(1, 2)} := by
    ext e
    simp only [history₂, edgeSet_flips₂, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, a, b, ha, hb, hab⟩
      · rfl
      · exfalso
        rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd ((depth_le ha).2 rfl) (by decide)
        · exact absurd (depth_le hb).1 (by decide)
    · rintro rfl
      exact ⟨.inl rfl, 1, 2, .single (by rfl), .refl, rfl⟩
  constructor
  · rintro ⟨-, h⟩
    change Odd {e | e ∈ history₂.flips.edgeSet ∧ ∃ a b,
      ReflTransGen (fun x y => history₂.parent y = some x) a 3 ∧
      ReflTransGen (fun x y => history₂.parent y = some x) b 2 ∧ e = s(a, b)}.ncard at h
    rw [h₃, Set.ncard_pair (by decide)] at h
    exact absurd h (by decide)
  · refine ⟨by decide, ?_⟩
    change Odd {e | e ∈ history₂.flips.edgeSet ∧ ∃ a b,
      ReflTransGen (fun x y => history₂.parent y = some x) a 4 ∧
      ReflTransGen (fun x y => history₂.parent y = some x) b 2 ∧ e = s(a, b)}.ncard
    rw [h₄, Set.ncard_singleton]
    decide

private theorem two_lt_top : (2 : WithTop ℝ) < ⊤ := WithTop.coe_lt_top 2

private theorem history₂_isValid : history₂.IsValid := by
  refine ⟨![0, 1, 1, 2, 2], ![(1 : ℝ), (2 : ℝ), ⊤, ⊤, ⊤], fun e => if e = s(1, 2) then 1 else 2,
    ?_, ?_, ?_, ?_⟩
  · intro u
    fin_cases u <;> simp [two_lt_top]
  · intro u
    fin_cases u <;> simp [history₂, tree]
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [history₂, tree, par]
  · intro u w h
    simp only [history₂, flips₂, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h
    obtain ⟨h | h, -⟩ := h <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Sym2.eq_swap, two_lt_top]

/-- Non-vacuity of validity: with creation times `0, 1, 1, 2, 2`, duplication times `1` and `2`
for the internal nodes `0` and `1` and `∞` for the leaves, and flip times `1` for `{1, 2}` and
`2` for `{3, 2}`, every flip happens while both of its endpoints exist. -/
example : history₂.IsValid := history₂_isValid

/-- Hence `history₂` has no blocking loop of any length `k ≥ 1`. -/
example (k : ℕ) (hk : 1 ≤ k) (u v : Fin k → Fin 5) : ¬ history₂.IsBlockingLoop k u v :=
  (History.isValid_iff_forall_not_isBlockingLoop _).1 history₂_isValid k hk u v

/-- A flip edge from the root `0` to its grandchild `3`, which is no tree edge, is a `1`-blocking
loop: `0` is a proper ancestor of `3`. So the history with this flip edge is not valid. -/
example : ∃ H : History (Fin 5), H.IsBlockingLoop 1 ![0] ![3] ∧ ¬ H.IsValid := by
  let H : History (Fin 5) :=
    { toDuplicationForest := tree
      flips := SimpleGraph.fromEdgeSet {s(0, 3)}
      flips_nontree := by
        intro u v h
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at h
        rcases Sym2.eq_iff.1 h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tree, par] }
  have hloop : H.IsBlockingLoop 1 ![0] ![3] := by
    refine ⟨fun i => ?_, Function.injective_of_subsingleton _, fun i => ?_⟩ <;> fin_cases i
    · simp [H]
    · exact .tail (.single (b := 1) (by rfl)) (by rfl)
  exact ⟨H, hloop, fun hv => (H.isValid_iff_forall_not_isBlockingLoop.1 hv) 1 le_rfl _ _ hloop⟩

/-! ### Two trees

Node `0` duplicates into `1` and `2`, and node `3` into `4` and `5`; all four leaves are
Present. -/

private def par₂ : Fin 6 → Option (Fin 6)
  | 1 | 2 => some 0
  | 4 | 5 => some 3
  | _ => none

private def forest : DuplicationForest (Fin 6) where
  parent := par₂
  wellFounded :=
    Subrelation.wf (r := InvImage (· < ·) fun x : Fin 6 => if x = 0 ∨ x = 3 then 0 else 1)
    (fun {x y} h => by fin_cases x <;> fin_cases y <;> simp_all [par₂, InvImage])
    (InvImage.wf _ Nat.lt_wfRel.wf)
  two_children := by
    rintro u ⟨v, hv⟩
    fin_cases u
    · exact ⟨1, 2, by decide, by decide⟩
    rotate_left 2
    · exact ⟨4, 5, by decide, by decide⟩
    all_goals fin_cases v <;> simp [par₂] at hv
  present := {1, 2, 4, 5}
  present_isLeaf := by
    intro u hu v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> fin_cases v <;> simp [par₂]
  finite := inferInstance

/-- Flip edges `{0, 4}` and `{3, 1}` between the two trees form a `2`-blocking loop, although
neither joins a node to its own descendant: `3` is a proper ancestor of `4` and `0` of `1`. So the
history with these flip edges is not valid. -/
example : ∃ H : History (Fin 6), H.IsBlockingLoop 2 ![0, 3] ![4, 1] ∧ ¬ H.IsValid := by
  let H : History (Fin 6) :=
    { toDuplicationForest := forest
      flips := SimpleGraph.fromEdgeSet {s(0, 4), s(3, 1)}
      flips_nontree := by
        intro u v h
        simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        obtain ⟨h | h, -⟩ := h <;> rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [forest, par₂] }
  have hloop : H.IsBlockingLoop 2 ![0, 3] ![4, 1] := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> simp [H]
    · fin_cases i <;> fin_cases j <;> simp_all
    · fin_cases i
      · exact .single (by rfl)
      · exact .single (by rfl)
  exact ⟨H, hloop, fun hv => (H.isValid_iff_forall_not_isBlockingLoop.1 hv) 2 one_le_two _ _ hloop⟩

/-- The bound `1 ≤ k` is needed: the empty family of flip edges (`k = 0`) is a blocking loop of
every history. -/
example (H : History (Fin 5)) : H.IsBlockingLoop 0 Fin.elim0 Fin.elim0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end Domains.Biology.ComputationalBiology.NetworkHistory.Tests
