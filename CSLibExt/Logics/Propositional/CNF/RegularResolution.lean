/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.ResolutionProof
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Pairing

/-! # Regular resolution and the variable-copy padding of Buss and Yolcu -/

public section

namespace Cslib.Logic.LegacyPL

namespace CNF.ResolutionProof

/-- A Buss–Yolcu resolution step, using the existing indexed proof data but reading clauses
as sets of literals. A resolved variable must occur with the indicated signs in the premises
and must not survive in the resolvent. -/
def SetStepValid (F : CNF) (p : ResolutionProof) (i : Nat) : Prop :=
  match p[i]? with
  | none => False
  | some (.leaf c) => ∃ d ∈ F, c.toFinset = d.toFinset
  | some (.resolve x j k c) =>
    j < i ∧ k < i ∧
    (x, true) ∈ p.clauseAt j ∧ (x, false) ∈ p.clauseAt k ∧
    (x, false) ∉ p.clauseAt j ∧ (x, true) ∉ p.clauseAt k ∧
    c.toFinset = (CNFClause.resolvent x (p.clauseAt j) (p.clauseAt k)).toFinset

/-- A refutation in the set-of-clauses presentation: a nonempty sequence of pairwise distinct
clause sets with valid steps and the empty clause at the end. Its size is the array length.

Source: [S. Buss and E. Yolcu, *Regular Resolution Effectively Simulates Resolution*
(Definitions 2.1–2.2, arXiv version p. 3)][buss2024regular]. -/
def IsSetRefutation (F : CNF) (p : ResolutionProof) : Prop :=
  0 < p.size ∧ p.clauseAt (p.size - 1) = [] ∧
  (List.ofFn fun i : Fin p.size ↦ (p.clauseAt i.val).toFinset).Nodup ∧
  ∀ i < p.size, p.SetStepValid F i

/-- A directed edge runs from a premise index to the resolution step using it. -/
def Edge (p : ResolutionProof) (i j : Nat) : Prop :=
  i < j ∧ ∃ x l r c, p[j]? = some (.resolve x l r c) ∧ (i = l ∨ i = r)

/-- A nonempty directed path of valid indices, in premise-to-conclusion order. -/
def IsPath (p : ResolutionProof) (nodes : List Nat) : Prop :=
  nodes ≠ [] ∧ (∀ i ∈ nodes, i < p.size) ∧ nodes.IsChain p.Edge

/-- The pivot at a resolution step; leaves have no pivot. -/
def pivotAt (p : ResolutionProof) (i : Nat) : Option Nat :=
  match p[i]? with
  | some (.resolve x _ _ _) => some x
  | _ => none

/-- A proof is regular when no pivot variable repeats along any directed path. The pivot
of an inference belongs to an edge arriving at that inference, not to the starting vertex.

Source: [S. Buss and E. Yolcu, *Regular Resolution Effectively Simulates Resolution*
(Definition 2.4, arXiv version p. 3)][buss2024regular]. -/
def IsRegular (p : ResolutionProof) : Prop :=
  ∀ path, p.IsPath path → ((path.drop 1).filterMap p.pivotAt).Nodup

/-- Proof height is the maximum number of edges in a directed path. -/
def HasHeight (p : ResolutionProof) (h : Nat) : Prop :=
  (∀ path, p.IsPath path → path.length - 1 ≤ h) ∧
  ∃ path, p.IsPath path ∧ path.length - 1 = h

end CNF.ResolutionProof

/-- The distinct variable indices occurring in the formula. -/
def CNF.resolutionVariables (F : CNF) : List Nat := (F.flatten.map Prod.fst).eraseDups

private def freshBase (F : CNF) : Nat := F.resolutionVariables.foldr max 0 + 1

private theorem le_foldr_max_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact Nat.le_max_left _ _
    · exact (ih hy).trans (Nat.le_max_right _ _)

/-- The copy of variable `x` at zero-based level `j`, with the original variable used at the
highest level `h - 1`. Lower levels of variables occurring in `F` use fresh indices. -/
def CNF.resolutionCopy (F : CNF) (h x j : Nat) : Nat :=
  if j + 1 < h then freshBase F + Nat.pair x j else x

/-- The height-budget padding: append both implication clauses equating adjacent copies of
each variable. The original CNF is kept verbatim, and zero or one level adds no clauses.

Source: [S. Buss and E. Yolcu, *Regular Resolution Effectively Simulates Resolution*
(Theorem 3.1, equation (1), arXiv version pp. 3–4)][buss2024regular]. -/
def CNF.regularResolutionPadding (F : CNF) (h : Nat) : CNF :=
  F ++ F.resolutionVariables.flatMap fun x ↦ (List.range (h - 1)).flatMap fun j ↦
    let a := F.resolutionCopy h x j
    let b := F.resolutionCopy h x (j + 1)
    [[(a, false), (b, true)], [(a, true), (b, false)]]

/-- The adjacent-copy clauses preserve satisfiability for every budget. -/
theorem CNF.regularResolutionPadding_sat_iff (F : CNF) (h : Nat) :
    CNFSat (F.regularResolutionPadding h) ↔ CNFSat F := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, fun c hc ↦ hv c (List.mem_append_left _ hc)⟩
  · rintro ⟨v, hv⟩
    let w (y : Nat) := if y < freshBase F then v y else v (Nat.unpair (y - freshBase F)).1
    have hold {x : Nat} (hx : x ∈ F.resolutionVariables) : w x = v x := by
      exact ite_eq_left (Nat.lt_succ_of_le (le_foldr_max_of_mem hx))
    have hcopy {x : Nat} (hx : x ∈ F.resolutionVariables) (j : Nat) :
        w (F.resolutionCopy h x j) = v x := by
      unfold CNF.resolutionCopy
      split
      · simp [w, Nat.not_lt.mpr (Nat.le_add_right ..)]
      · exact hold hx
    refine ⟨w, fun c hc ↦ ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨x, b, hl, he⟩ := hv c hc
      refine ⟨x, b, hl, (hold ?_).trans he⟩
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨(x, b), List.mem_flatten.mpr ⟨c, hc, hl⟩,
        rfl⟩)
    · obtain ⟨x, hx, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> cases hb : v x
      · exact ⟨_, false, by simp, (hcopy hx j).trans hb⟩
      · exact ⟨_, true, by simp, (hcopy hx (j + 1)).trans hb⟩
      · exact ⟨_, false, by simp, (hcopy hx (j + 1)).trans hb⟩
      · exact ⟨_, true, by simp, (hcopy hx j).trans hb⟩

end Cslib.Logic.LegacyPL
