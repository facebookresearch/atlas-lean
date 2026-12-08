/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.ResolutionSize
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Resolution proofs as checkable data

Raw resolution proofs as arrays of steps: leaves holding input clauses and
resolve nodes holding a pivot variable, parent array indices, and the stored
clause label. Occurrence width and parent-use counts are total measures on the
raw data. The checker validates leaves against the formula, parent bounds,
pivot membership on both sides, exact resolvents, the goal clause, and support
of every non-last step. Checked proofs are sound for resolution derivability.
Tree derivations embed as proofs by depth-first postorder, preserving node
count and occurrence width.
Checked tree-like proofs read back as tree derivations with matching node
count and occurrence width.
-/

@[expose] public section

namespace Cslib
namespace Logic
namespace LegacyPL
namespace CNF

/-- A step of a raw resolution proof: an input leaf or a resolve node with
parent array indices and the stored clause label. -/
inductive ResolutionStep
  | leaf (clause : CNFClause)
  | resolve (x left right : Nat) (clause : CNFClause)
  deriving DecidableEq, Repr

/-- The stored clause label of a step. -/
def ResolutionStep.clause : ResolutionStep → CNFClause
  | .leaf c => c
  | .resolve _ _ _ c => c

/-- A raw resolution proof: an array of steps; node count is `Array.size`. -/
abbrev ResolutionProof := Array ResolutionStep

/-- Stored clause at an index, or `[]` when out of bounds (bounds are checked
separately wherever this default could matter). -/
def ResolutionProof.clauseAt (p : ResolutionProof) (i : Nat) : CNFClause :=
  (p[i]?.map ResolutionStep.clause).getD []

/-- Parent-slot uses of one step: one per slot equal to `i`. -/
def ResolutionStep.usesAt (s : ResolutionStep) (i : Nat) : Nat :=
  match s with
  | .leaf _ => 0
  | .resolve _ j k _ => (if j = i then 1 else 0) + (if k = i then 1 else 0)

/-- Occurrence width: the largest stored clause list length over all steps
(duplicates counted; NOT distinct-literal width); `0` on empty proofs. -/
def ResolutionProof.width (p : ResolutionProof) : Nat :=
  p.foldl (fun m s => max m s.clause.length) 0

/-- Parent-slot uses of position `i` over all resolve steps, with multiplicity
(a step with both parents `i` counts `2`). -/
def ResolutionProof.useCount (p : ResolutionProof) (i : Nat) : Nat :=
  p.foldl (fun n s => n + ResolutionStep.usesAt s i) 0

/-- Tree-like shape: every non-last position occurs in exactly one parent slot.
On raw data alone this asserts no derivability meaning; a tree-like proof is a
checked proof with this property. -/
def ResolutionProof.TreeLike (p : ResolutionProof) : Prop :=
  ∀ i, i < p.size - 1 → p.useCount i = 1

/-- Tree-like shape is decidable by checking the bounded range. -/
instance ResolutionProof.decTreeLike (p : ResolutionProof) : Decidable p.TreeLike := by
  unfold ResolutionProof.TreeLike
  exact decidable_of_iff' ((List.range (p.size - 1)).all
    (fun i => decide (p.useCount i = 1)) = true)
    ⟨fun h => List.all_eq_true.mpr
        (fun x hx => decide_eq_true (h x (List.mem_range.mp hx))),
      fun h i hi => of_decide_eq_true
        (List.all_eq_true.mp h i (List.mem_range.mpr hi))⟩

/-- Validity of the step at position `i`: leaves must occur in `F`; resolve
nodes need earlier parents, pivot membership on both sides, and the exact
resolvent label. -/
def ResolutionProof.stepValid (F : CNF) (p : ResolutionProof)
    (i : Nat) : Bool :=
  match p[i]? with
  | none => false
  | some (.leaf c) => decide (c ∈ F)
  | some (.resolve x j k c) =>
    decide (j < i) && decide (k < i) &&
      decide ((x, true) ∈ ResolutionProof.clauseAt p j) &&
      decide ((x, false) ∈ ResolutionProof.clauseAt p k) &&
      decide (c = CNFClause.resolvent x (ResolutionProof.clauseAt p j)
        (ResolutionProof.clauseAt p k))

/-- Checker for raw resolution proofs: nonempty, every step valid, last stored
clause equals the goal, every non-last step used at least once. -/
def ResolutionProof.check (F : CNF) (p : ResolutionProof) (C : CNFClause) : Bool :=
  decide (0 < p.size) &&
    (List.range p.size).all (ResolutionProof.stepValid F p) &&
    decide (ResolutionProof.clauseAt p (p.size - 1) = C) &&
    (List.range (p.size - 1)).all (fun i => decide (0 < p.useCount i))

/-- Every stored clause of a fully valid proof is derivable. -/
private theorem ResolutionProof.valid_derivable (F : CNF) (p : ResolutionProof)
    (hall : ∀ i, i < p.size → ResolutionProof.stepValid F p i = true)
    (i : Nat) :
    i < p.size → F.ResolutionDerivable (ResolutionProof.clauseAt p i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hv := hall i hi
    cases hp : p[i]? with
    | none =>
      unfold ResolutionProof.stepValid at hv
      simp [hp] at hv
    | some s =>
      revert hp
      cases s with
      | leaf c =>
        intro hp
        unfold ResolutionProof.stepValid at hv
        simp only [hp] at hv
        have hmem : c ∈ F := of_decide_eq_true hv
        have hci : ResolutionProof.clauseAt p i = c := by
          simp [ResolutionProof.clauseAt, ResolutionStep.clause, hp]
        rw [hci]
        exact ResolutionDerivable.ax hmem
      | resolve x j k c =>
        intro hp
        unfold ResolutionProof.stepValid at hv
        simp only [hp, Bool.and_eq_true] at hv
        obtain ⟨⟨⟨⟨hji, hki⟩, hmem1⟩, hmem2⟩, heq⟩ := hv
        have hji' : j < i := of_decide_eq_true hji
        have hki' : k < i := of_decide_eq_true hki
        have hmem1' : (x, true) ∈ ResolutionProof.clauseAt p j :=
          of_decide_eq_true hmem1
        have hmem2' : (x, false) ∈ ResolutionProof.clauseAt p k :=
          of_decide_eq_true hmem2
        have heq' :
            c = CNFClause.resolvent x (ResolutionProof.clauseAt p j)
              (ResolutionProof.clauseAt p k) := of_decide_eq_true heq
        have dj : F.ResolutionDerivable (ResolutionProof.clauseAt p j) :=
          ih j hji' (lt_trans hji' hi)
        have dk : F.ResolutionDerivable (ResolutionProof.clauseAt p k) :=
          ih k hki' (lt_trans hki' hi)
        have hci : ResolutionProof.clauseAt p i = c := by
          simp [ResolutionProof.clauseAt, ResolutionStep.clause, hp]
        rw [hci, heq']
        exact ResolutionDerivable.resolve x dj dk hmem1' hmem2'

/-- Soundness of the checker: a checked clause is derivable by resolution. -/
theorem ResolutionProof.checker_sound {F : CNF} {p : ResolutionProof}
    {C : CNFClause} (h : p.check F C = true) : F.ResolutionDerivable C := by
  unfold ResolutionProof.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hpos, hvalid⟩, hlast⟩, -⟩ := h
  have hpos' : 0 < p.size := of_decide_eq_true hpos
  have hall : ∀ i, i < p.size → ResolutionProof.stepValid F p i = true := by
    intro i hi
    exact List.all_eq_true.mp hvalid i (List.mem_range.mpr hi)
  have hlastlt : p.size - 1 < p.size := by omega
  have hder :
      F.ResolutionDerivable (ResolutionProof.clauseAt p (p.size - 1)) :=
    ResolutionProof.valid_derivable F p hall (p.size - 1) hlastlt
  have heq : ResolutionProof.clauseAt p (p.size - 1) = C :=
    of_decide_eq_true hlast
  rw [heq] at hder
  exact hder

/-- Shift parent indices of a step by `n`: leaves are unchanged and resolve
parents are increased by `n`. Stored clause labels are preserved. -/
def ResolutionStep.shift (n : Nat) : ResolutionStep → ResolutionStep
  | .leaf c => .leaf c
  | .resolve x j k c => .resolve x (j + n) (k + n) c

/-- Shifting a step preserves its stored clause label. -/
private theorem ResolutionStep.shift_clause (s : ResolutionStep) (n : Nat) :
    (s.shift n).clause = s.clause := by
  cases s <;> rfl

/-- Encode a tree derivation as a raw resolution proof by depth-first
postorder: the left encoding, then the right encoding with parent indices
shifted past the left part, then the resolve step joining the two roots.
Shared subtrees are unfolded rather than shared. -/
def TreeDerivation.toProof {φ : CNF} {C : CNFClause} :
    TreeDerivation φ C → ResolutionProof
  | .ax _ => #[.leaf C]
  | @TreeDerivation.resolve _ x C D hC hD _ _ =>
      (hC.toProof ++ Array.map (ResolutionStep.shift hC.toProof.size) hD.toProof).push
        (.resolve x (hC.toProof.size - 1) (hC.toProof.size + hD.toProof.size - 1)
          (CNFClause.resolvent x C D))

/-- The encoding preserves node count. -/
theorem TreeDerivation.toProof_size {φ : CNF} {C : CNFClause}
    (d : TreeDerivation φ C) : d.toProof.size = d.size := by
  induction d with
  | ax _ => simp [TreeDerivation.toProof, TreeDerivation.size]
  | resolve _ _ _ _ _ ihC ihD =>
      simp only [TreeDerivation.toProof, TreeDerivation.size, Array.size_append,
        Array.size_map, Array.size_push]
      omega

/-- Folding max-clause-length over a list from `m` equals the max of `m` and
folding from `0`. -/
private theorem ResolutionProof.foldl_max_from_list (l : List ResolutionStep)
    (m : Nat) :
    List.foldl (fun m s => max m s.clause.length) m l =
      max m (List.foldl (fun m s => max m s.clause.length) 0 l) := by
  induction l generalizing m with
  | nil =>
      simp only [List.foldl_nil]
      omega
  | cons s l ih =>
      simp only [List.foldl_cons]
      rw [ih (max m s.clause.length), ih (max 0 s.clause.length)]
      omega

/-- Folding max-clause-length over a proof from `m` equals the max of `m`
and folding from `0`. -/
private theorem ResolutionProof.foldl_max_from (p : ResolutionProof) (m : Nat) :
    p.foldl (fun m s => max m s.clause.length) m =
      max m (p.foldl (fun m s => max m s.clause.length) 0) := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact ResolutionProof.foldl_max_from_list p.toList m

/-- Width of an appended proof is the max of the two widths. -/
private theorem ResolutionProof.width_append (p q : ResolutionProof) :
    ResolutionProof.width (p ++ q) =
      max (ResolutionProof.width p) (ResolutionProof.width q) := by
  unfold ResolutionProof.width
  rw [Array.foldl_append]
  exact ResolutionProof.foldl_max_from q _

/-- Shifting every step of a proof preserves occurrence width. -/
private theorem ResolutionProof.width_map_shift (p : ResolutionProof) (n : Nat) :
    ResolutionProof.width (Array.map (ResolutionStep.shift n) p) =
      ResolutionProof.width p := by
  simp only [ResolutionProof.width, Array.foldl_map, ResolutionStep.shift_clause]

/-- Pushing a step takes the max of the old width and the new label length. -/
private theorem ResolutionProof.width_push (p : ResolutionProof)
    (s : ResolutionStep) :
    ResolutionProof.width (p.push s) =
      max (ResolutionProof.width p) s.clause.length := by
  simp only [ResolutionProof.width, Array.foldl_push]

/-- The encoding preserves occurrence width. -/
theorem TreeDerivation.toProof_width {φ : CNF} {C : CNFClause}
    (d : TreeDerivation φ C) : ResolutionProof.width d.toProof = d.width := by
  induction d with
  | ax _ =>
      simp [TreeDerivation.toProof, TreeDerivation.width, ResolutionProof.width,
        ResolutionStep.clause]
  | resolve _ _ _ _ _ ihC ihD =>
      simp only [TreeDerivation.toProof, TreeDerivation.width,
        ResolutionStep.clause, ResolutionProof.width_push,
        ResolutionProof.width_append, ResolutionProof.width_map_shift]
      omega

/-- The stored clause at the pushed position is the pushed label. -/
private theorem ResolutionProof.clauseAt_push_self (p : ResolutionProof)
    (s : ResolutionStep) :
    ResolutionProof.clauseAt (p.push s) p.size = s.clause := by
  simp [ResolutionProof.clauseAt]

/-- The last stored clause of a pushed proof is the pushed label. -/
private theorem ResolutionProof.clauseAt_push_last (p : ResolutionProof)
    (s : ResolutionStep) :
    ResolutionProof.clauseAt (p.push s) ((p.push s).size - 1) = s.clause := by
  have h : (p.push s).size - 1 = p.size := by
    rw [Array.size_push]
    omega
  rw [h]
  exact ResolutionProof.clauseAt_push_self p s

/-- The last stored clause of the encoding is the conclusion. -/
theorem TreeDerivation.toProof_last {φ : CNF} {C : CNFClause}
    (d : TreeDerivation φ C) :
    ResolutionProof.clauseAt d.toProof (d.toProof.size - 1) = C := by
  induction d with
  | ax _ =>
      simp [TreeDerivation.toProof, ResolutionProof.clauseAt, ResolutionStep.clause]
  | resolve _ _ _ _ _ _ _ =>
      simp only [TreeDerivation.toProof, ResolutionProof.clauseAt_push_last,
        ResolutionStep.clause]

/-- Every tree derivation has at least one node. -/
private theorem TreeDerivation.size_pos {φ : CNF} {C : CNFClause}
    (d : TreeDerivation φ C) : 0 < d.size := by
  cases d with
  | ax _ => simp [TreeDerivation.size]
  | resolve _ _ _ _ _ => simp only [TreeDerivation.size]; omega

/-- Clause lookup under append on the left part. -/
private theorem ResolutionProof.clauseAt_append_left (p q : ResolutionProof)
    (i : Nat) (hi : i < p.size) :
    ResolutionProof.clauseAt (p ++ q) i = ResolutionProof.clauseAt p i := by
  simp only [ResolutionProof.clauseAt, Array.getElem?_append_left hi]

/-- Clause lookup under append on the right part. -/
private theorem ResolutionProof.clauseAt_append_right (p q : ResolutionProof)
    (i : Nat) :
    ResolutionProof.clauseAt (p ++ q) (p.size + i) =
      ResolutionProof.clauseAt q i := by
  unfold ResolutionProof.clauseAt
  rw [Array.getElem?_append_right (Nat.le_add_right p.size i),
    Nat.add_sub_cancel_left]

/-- Clause lookup is invariant under shifting every step. -/
private theorem ResolutionProof.clauseAt_map_shift (q : ResolutionProof)
    (n i : Nat) :
    ResolutionProof.clauseAt (Array.map (ResolutionStep.shift n) q) i =
      ResolutionProof.clauseAt q i := by
  simp only [ResolutionProof.clauseAt, Array.getElem?_map]
  have hmap : ∀ o : Option ResolutionStep,
      (o.map (ResolutionStep.shift n)).map ResolutionStep.clause =
        o.map ResolutionStep.clause := by
    intro o
    cases o with
    | none => rfl
    | some s =>
        simp only [Option.map_some, ResolutionStep.shift_clause]
  rw [hmap]

/-- Clause lookup under push at old indices. -/
private theorem ResolutionProof.clauseAt_push_old (p : ResolutionProof)
    (s : ResolutionStep) (i : Nat) (hi : i < p.size) :
    ResolutionProof.clauseAt (p.push s) i = ResolutionProof.clauseAt p i := by
  have hne : i ≠ p.size := by omega
  simp only [ResolutionProof.clauseAt, Array.getElem?_push,
    ite_eq_right hne]

/-- Step validity in the left encoding stays valid after append. -/
private theorem ResolutionProof.stepValid_append_left {F : CNF}
    {p q : ResolutionProof} {i : Nat}
    (h : ResolutionProof.stepValid F p i = true) (hi : i < p.size) :
    ResolutionProof.stepValid F (p ++ q) i = true := by
  have hget : (p ++ q)[i]? = p[i]? := Array.getElem?_append_left hi
  unfold ResolutionProof.stepValid at h ⊢
  rw [hget]
  cases hp : p[i]? with
  | none =>
      simp [hp] at h
  | some s =>
      revert hp
      cases s with
      | leaf c =>
          intro hp
          simp only [hp] at h ⊢
          exact h
      | resolve x j k c =>
          intro hp
          simp only [hp, Bool.and_eq_true] at h ⊢
          obtain ⟨⟨⟨⟨hji, hki⟩, hmem1⟩, hmem2⟩, heq⟩ := h
          have hjp : j < p.size := lt_trans (of_decide_eq_true hji) hi
          have hkp : k < p.size := lt_trans (of_decide_eq_true hki) hi
          rw [ResolutionProof.clauseAt_append_left _ _ _ hjp,
            ResolutionProof.clauseAt_append_left _ _ _ hkp]
          exact ⟨⟨⟨⟨hji, hki⟩, hmem1⟩, hmem2⟩, heq⟩

/-- Step validity stays valid after pushing another step. -/
private theorem ResolutionProof.stepValid_push {F : CNF} {p : ResolutionProof}
    {s : ResolutionStep} {i : Nat}
    (h : ResolutionProof.stepValid F p i = true) (hi : i < p.size) :
    ResolutionProof.stepValid F (p.push s) i = true := by
  have hget : (p.push s)[i]? = p[i]? := by
    rw [Array.getElem?_push, ite_eq_right (by omega : i ≠ p.size)]
  unfold ResolutionProof.stepValid at h ⊢
  rw [hget]
  cases hp : p[i]? with
  | none =>
      simp [hp] at h
  | some s =>
      revert hp
      cases s with
      | leaf c =>
          intro hp
          simp only [hp] at h ⊢
          exact h
      | resolve x j k c =>
          intro hp
          simp only [hp, Bool.and_eq_true] at h ⊢
          obtain ⟨⟨⟨⟨hji, hki⟩, hmem1⟩, hmem2⟩, heq⟩ := h
          have hjp : j < p.size := lt_trans (of_decide_eq_true hji) hi
          have hkp : k < p.size := lt_trans (of_decide_eq_true hki) hi
          rw [ResolutionProof.clauseAt_push_old _ _ _ hjp,
            ResolutionProof.clauseAt_push_old _ _ _ hkp]
          exact ⟨⟨⟨⟨hji, hki⟩, hmem1⟩, hmem2⟩, heq⟩

/-- Step validity in the right encoding transfers to the shifted position in
the concatenated proof. -/
private theorem ResolutionProof.stepValid_concat_right {F : CNF}
    {A B : ResolutionProof} {j : Nat}
    (h : ResolutionProof.stepValid F B j = true) :
    ResolutionProof.stepValid F (A ++ Array.map (ResolutionStep.shift A.size) B)
      (A.size + j) = true := by
  have happ : (A ++ Array.map (ResolutionStep.shift A.size) B)[A.size + j]? =
      (Array.map (ResolutionStep.shift A.size) B)[j]? := by
    rw [Array.getElem?_append_right (Nat.le_add_right A.size j),
      Nat.add_sub_cancel_left]
  have hmap : (Array.map (ResolutionStep.shift A.size) B)[j]? =
      (B[j]?).map (ResolutionStep.shift A.size) := by
    rw [Array.getElem?_map]
  unfold ResolutionProof.stepValid at h ⊢
  rw [happ, hmap]
  cases hp : B[j]? with
  | none =>
      simp [hp] at h
  | some s =>
      revert hp
      cases s with
      | leaf c =>
          intro hp
          simp only [hp, Option.map_some, ResolutionStep.shift] at h ⊢
          exact h
      | resolve y u v c =>
          intro hp
          simp only [hp, Option.map_some, ResolutionStep.shift,
            Bool.and_eq_true] at h ⊢
          obtain ⟨⟨⟨⟨huj, hvj⟩, hmem1⟩, hmem2⟩, heq⟩ := h
          have huj' : u < j := of_decide_eq_true huj
          have hvj' : v < j := of_decide_eq_true hvj
          have h1 : decide (u + A.size < A.size + j) = true :=
            decide_eq_true (by omega)
          have h2 : decide (v + A.size < A.size + j) = true :=
            decide_eq_true (by omega)
          have hcu : ResolutionProof.clauseAt
              (A ++ Array.map (ResolutionStep.shift A.size) B) (u + A.size) =
              ResolutionProof.clauseAt B u := by
            rw [Nat.add_comm u A.size, ResolutionProof.clauseAt_append_right,
              ResolutionProof.clauseAt_map_shift]
          have hcv : ResolutionProof.clauseAt
              (A ++ Array.map (ResolutionStep.shift A.size) B) (v + A.size) =
              ResolutionProof.clauseAt B v := by
            rw [Nat.add_comm v A.size, ResolutionProof.clauseAt_append_right,
              ResolutionProof.clauseAt_map_shift]
          rw [hcu, hcv]
          exact ⟨⟨⟨⟨h1, h2⟩, hmem1⟩, hmem2⟩, heq⟩

/-- Shifting a step preserves its parent-slot uses at the shifted index. -/
private theorem ResolutionStep.usesAt_shift (s : ResolutionStep) (n i : Nat) :
    ResolutionStep.usesAt (ResolutionStep.shift n s) (n + i) =
      ResolutionStep.usesAt s i := by
  cases s with
  | leaf _ => rfl
  | resolve y u v c =>
      have e1 : (u + n = n + i) ↔ (u = i) := by omega
      have e2 : (v + n = n + i) ↔ (v = i) := by omega
      simp only [ResolutionStep.shift, ResolutionStep.usesAt, e1, e2]

/-- Folding an additive step function from `m` adds `m` to folding from `0`. -/
private theorem ResolutionProof.foldl_add_from_list (l : List ResolutionStep)
    (g : ResolutionStep → Nat) (m : Nat) :
    List.foldl (fun n s => n + g s) m l =
      m + List.foldl (fun n s => n + g s) 0 l := by
  induction l generalizing m with
  | nil =>
      simp only [List.foldl_nil]
      omega
  | cons s l ih =>
      simp only [List.foldl_cons]
      rw [ih (m + g s), ih (0 + g s)]
      omega

/-- Folding an additive step function over a proof from `m` adds `m` to
folding from `0`. -/
private theorem ResolutionProof.foldl_add_from (p : ResolutionProof)
    (g : ResolutionStep → Nat) (m : Nat) :
    p.foldl (fun n s => n + g s) m =
      m + p.foldl (fun n s => n + g s) 0 := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact ResolutionProof.foldl_add_from_list p.toList g m

/-- Parent-slot uses add over append. -/
private theorem ResolutionProof.useCount_append (p q : ResolutionProof)
    (i : Nat) :
    ResolutionProof.useCount (p ++ q) i =
      ResolutionProof.useCount p i + ResolutionProof.useCount q i := by
  unfold ResolutionProof.useCount
  rw [Array.foldl_append]
  exact ResolutionProof.foldl_add_from q _ _

/-- Parent-slot uses under push add the pushed step's uses. -/
private theorem ResolutionProof.useCount_push (p : ResolutionProof)
    (s : ResolutionStep) (i : Nat) :
    ResolutionProof.useCount (p.push s) i =
      ResolutionProof.useCount p i + ResolutionStep.usesAt s i := by
  simp only [ResolutionProof.useCount, Array.foldl_push]

/-- Parent-slot uses of a shifted proof at the shifted index agree with the
original proof. -/
private theorem ResolutionProof.useCount_map_shift (q : ResolutionProof)
    (n i : Nat) :
    ResolutionProof.useCount (Array.map (ResolutionStep.shift n) q) (n + i) =
      ResolutionProof.useCount q i := by
  simp only [ResolutionProof.useCount, Array.foldl_map,
    ResolutionStep.usesAt_shift]

/-- Every step of a checked proof is valid. -/
private theorem ResolutionProof.stepValid_of_check {F : CNF}
    {p : ResolutionProof} {C : CNFClause}
    (h : ResolutionProof.check F p C = true) (i : Nat) (hi : i < p.size) :
    ResolutionProof.stepValid F p i = true := by
  unfold ResolutionProof.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, hvalid⟩, -⟩, -⟩ := h
  exact List.all_eq_true.mp hvalid i (List.mem_range.mpr hi)

/-- Every non-last position of a checked proof is used at least once. -/
private theorem ResolutionProof.support_of_check {F : CNF}
    {p : ResolutionProof} {C : CNFClause}
    (h : ResolutionProof.check F p C = true) (i : Nat)
    (hi : i < p.size - 1) : 0 < ResolutionProof.useCount p i := by
  unfold ResolutionProof.check at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, -⟩, hsupp⟩ := h
  have htrue : decide (0 < ResolutionProof.useCount p i) = true :=
    List.all_eq_true.mp hsupp i (List.mem_range.mpr hi)
  exact of_decide_eq_true htrue

/-- Every step of a resolve-node encoding is valid, given checked subtree
encodings. -/
private theorem ResolutionProof.stepValid_toProof_resolve {φ : CNF} {x : Nat}
    {C D : CNFClause} {hC : TreeDerivation φ C} {hD : TreeDerivation φ D}
    {hxC : (x, true) ∈ C} {hxD : (x, false) ∈ D}
    (ihC : ResolutionProof.check φ hC.toProof C = true)
    (ihD : ResolutionProof.check φ hD.toProof D = true)
    (i : Nat)
    (hi : i < (TreeDerivation.resolve x hC hD hxC hxD).toProof.size) :
    ResolutionProof.stepValid φ
      (TreeDerivation.resolve x hC hD hxC hxD).toProof i = true := by
  simp only [TreeDerivation.toProof] at hi ⊢
  set A := hC.toProof with hAdef
  set B := hD.toProof with hBdef
  set P := A ++ Array.map (ResolutionStep.shift A.size) B with hPdef
  set s := ResolutionStep.resolve x (A.size - 1) (A.size + B.size - 1)
    (CNFClause.resolvent x C D) with hsdef
  have ha : 0 < A.size := by
    have h := TreeDerivation.size_pos hC
    rw [hAdef, TreeDerivation.toProof_size]
    exact h
  have hb : 0 < B.size := by
    have h := TreeDerivation.size_pos hD
    rw [hBdef, TreeDerivation.toProof_size]
    exact h
  have hPsize : P.size = A.size + B.size := by
    simp only [hPdef, Array.size_append, Array.size_map]
  have hEsize : (P.push s).size = A.size + B.size + 1 := by
    simp only [Array.size_push, hPsize]
  rw [hEsize] at hi
  by_cases hiA : i < A.size
  · have hAi : ResolutionProof.stepValid φ A i = true :=
      ResolutionProof.stepValid_of_check ihC i hiA
    have hPi : ResolutionProof.stepValid φ P i = true := by
      rw [hPdef]
      exact ResolutionProof.stepValid_append_left hAi hiA
    exact ResolutionProof.stepValid_push hPi (by omega)
  · by_cases hiP : i < A.size + B.size
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : A.size ≤ i)
      have hj : j < B.size := by omega
      have hBj : ResolutionProof.stepValid φ B j = true :=
        ResolutionProof.stepValid_of_check ihD j hj
      have hPj : ResolutionProof.stepValid φ P (A.size + j) = true := by
        rw [hPdef]
        exact ResolutionProof.stepValid_concat_right hBj
      exact ResolutionProof.stepValid_push hPj (by omega)
    · have hiEq : i = A.size + B.size := by omega
      subst hiEq
      have hPeq : A.size + B.size = P.size := by omega
      have hget : (P.push s)[A.size + B.size]? =
          some (ResolutionStep.resolve x (A.size - 1) (A.size + B.size - 1)
            (CNFClause.resolvent x C D)) := by
        conv_lhs => rw [hPeq]
        rw [Array.getElem?_push_size, hsdef]
      have hcl : ResolutionProof.clauseAt (P.push s) (A.size - 1) = C := by
        have hLtP : A.size - 1 < P.size := by omega
        have hLtA : A.size - 1 < A.size := by omega
        have hL : ResolutionProof.clauseAt A (A.size - 1) = C :=
          TreeDerivation.toProof_last hC
        rw [ResolutionProof.clauseAt_push_old _ _ _ hLtP, hPdef,
          ResolutionProof.clauseAt_append_left _ _ _ hLtA]
        exact hL
      have hcr : ResolutionProof.clauseAt (P.push s) (A.size + B.size - 1) =
          D := by
        have hLtP : A.size + B.size - 1 < P.size := by omega
        have hEq : A.size + B.size - 1 = A.size + (B.size - 1) := by omega
        have hR : ResolutionProof.clauseAt B (B.size - 1) = D :=
          TreeDerivation.toProof_last hD
        rw [ResolutionProof.clauseAt_push_old _ _ _ hLtP, hPdef, hEq,
          ResolutionProof.clauseAt_append_right,
          ResolutionProof.clauseAt_map_shift]
        exact hR
      unfold ResolutionProof.stepValid
      simp only [hget, Bool.and_eq_true]
      have hb1 : decide (A.size - 1 < A.size + B.size) = true :=
        decide_eq_true (by omega)
      have hb2 : decide (A.size + B.size - 1 < A.size + B.size) = true :=
        decide_eq_true (by omega)
      have hm1 : decide ((x, true) ∈
          ResolutionProof.clauseAt (P.push s) (A.size - 1)) = true := by
        rw [hcl]
        exact decide_eq_true hxC
      have hm2 : decide ((x, false) ∈
          ResolutionProof.clauseAt (P.push s) (A.size + B.size - 1)) = true := by
        rw [hcr]
        exact decide_eq_true hxD
      have heq : decide (CNFClause.resolvent x C D = CNFClause.resolvent x
          (ResolutionProof.clauseAt (P.push s) (A.size - 1))
          (ResolutionProof.clauseAt (P.push s) (A.size + B.size - 1))) = true := by
        rw [hcl, hcr]
        exact decide_eq_true rfl
      exact ⟨⟨⟨⟨hb1, hb2⟩, hm1⟩, hm2⟩, heq⟩

/-- Every non-last position of a resolve-node encoding is used at least once,
given checked subtree encodings. -/
private theorem ResolutionProof.support_toProof_resolve {φ : CNF} {x : Nat}
    {C D : CNFClause} {hC : TreeDerivation φ C} {hD : TreeDerivation φ D}
    {hxC : (x, true) ∈ C} {hxD : (x, false) ∈ D}
    (ihC : ResolutionProof.check φ hC.toProof C = true)
    (ihD : ResolutionProof.check φ hD.toProof D = true)
    (i : Nat)
    (hi : i < (TreeDerivation.resolve x hC hD hxC hxD).toProof.size - 1) :
    0 < ResolutionProof.useCount
      (TreeDerivation.resolve x hC hD hxC hxD).toProof i := by
  simp only [TreeDerivation.toProof] at hi ⊢
  set A := hC.toProof with hAdef
  set B := hD.toProof with hBdef
  set P := A ++ Array.map (ResolutionStep.shift A.size) B with hPdef
  set s := ResolutionStep.resolve x (A.size - 1) (A.size + B.size - 1)
    (CNFClause.resolvent x C D) with hsdef
  have ha : 0 < A.size := by
    have h := TreeDerivation.size_pos hC
    rw [hAdef, TreeDerivation.toProof_size]
    exact h
  have hb : 0 < B.size := by
    have h := TreeDerivation.size_pos hD
    rw [hBdef, TreeDerivation.toProof_size]
    exact h
  have hPsize : P.size = A.size + B.size := by
    simp only [hPdef, Array.size_append, Array.size_map]
  have hEsize : (P.push s).size = A.size + B.size + 1 := by
    simp only [Array.size_push, hPsize]
  rw [hEsize] at hi
  have hi' : i < A.size + B.size := by omega
  have hpush : ResolutionProof.useCount (P.push s) i =
      ResolutionProof.useCount P i + ResolutionStep.usesAt s i :=
    ResolutionProof.useCount_push P s i
  have happ : ResolutionProof.useCount P i =
      ResolutionProof.useCount A i +
        ResolutionProof.useCount (Array.map (ResolutionStep.shift A.size) B)
          i := by
    rw [hPdef]
    exact ResolutionProof.useCount_append A _ i
  rw [hpush, happ]
  by_cases hiA : i < A.size
  · by_cases hiA' : i < A.size - 1
    · have hsup : 0 < ResolutionProof.useCount A i :=
        ResolutionProof.support_of_check ihC i hiA'
      omega
    · have hiEq : i = A.size - 1 := by omega
      subst hiEq
      have hs1 : 1 ≤ ResolutionStep.usesAt s (A.size - 1) := by
        rw [hsdef]
        simp only [ResolutionStep.usesAt]
        rw [ite_eq_left trivial]
        exact Nat.le_add_right 1 _
      omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : A.size ≤ i)
    have hj : j < B.size := by omega
    by_cases hj' : j < B.size - 1
    · have hsup : 0 < ResolutionProof.useCount B j :=
        ResolutionProof.support_of_check ihD j hj'
      have hmap : ResolutionProof.useCount
          (Array.map (ResolutionStep.shift A.size) B) (A.size + j) =
          ResolutionProof.useCount B j :=
        ResolutionProof.useCount_map_shift B A.size j
      rw [hmap]
      omega
    · have hjEq : j = B.size - 1 := by omega
      subst hjEq
      have hEq : A.size + (B.size - 1) = A.size + B.size - 1 := by omega
      have hrfl : A.size + B.size - 1 = A.size + B.size - 1 := rfl
      have hs2 : 1 ≤ ResolutionStep.usesAt s (A.size + (B.size - 1)) := by
        rw [hsdef]
        simp only [ResolutionStep.usesAt]
        rw [hEq, ite_eq_left hrfl]
        exact Nat.le_add_left 1 _
      omega

/-- The tree encoder produces a checked proof of the conclusion. -/
theorem TreeDerivation.check_toProof {φ : CNF} {C : CNFClause}
    (d : TreeDerivation φ C) : ResolutionProof.check φ d.toProof C = true := by
  induction d with
  | ax h =>
      simp [TreeDerivation.toProof, ResolutionProof.check,
        ResolutionProof.stepValid, ResolutionProof.clauseAt,
        ResolutionStep.clause, decide_eq_true h]
  | resolve _ _ _ _ _ ihC ihD =>
      unfold ResolutionProof.check
      simp only [Bool.and_eq_true]
      refine ⟨⟨⟨?hpos, ?hall⟩, ?hlast⟩, ?hsupp⟩
      · rw [TreeDerivation.toProof_size]
        simp only [TreeDerivation.size]
        exact decide_eq_true (by omega)
      · apply List.all_eq_true.mpr
        intro i hi
        exact ResolutionProof.stepValid_toProof_resolve ihC ihD i
          (List.mem_range.mp hi)
      · exact decide_eq_true (TreeDerivation.toProof_last _)
      · apply List.all_eq_true.mpr
        intro i hi
        exact decide_eq_true (ResolutionProof.support_toProof_resolve ihC ihD i
          (List.mem_range.mp hi))

/-- Folding an additive step function that vanishes on every list element
returns the starting accumulator. -/
private theorem ResolutionProof.foldl_const_zero_list (l : List ResolutionStep)
    (g : ResolutionStep → Nat) (m : Nat)
    (h : ∀ s ∈ l, g s = 0) :
    List.foldl (fun n s => n + g s) m l = m := by
  induction l generalizing m with
  | nil => simp only [List.foldl_nil]
  | cons s l ih =>
      have hs : g s = 0 := h s (List.mem_cons_self ..)
      simp only [List.foldl_cons, hs, Nat.add_zero]
      exact ih m (fun s' hs' => h s' (List.mem_cons_of_mem s hs'))

/-- Every list element of a proof is the step at some valid index. -/
private theorem ResolutionProof.step_of_mem_toList {p : ResolutionProof}
    {s : ResolutionStep} (hs : s ∈ p.toList) :
    ∃ t, t < p.size ∧ p[t]? = some s := by
  obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp hs
  have hi : i < p.size := by
    rw [← Array.length_toList]
    exact h
  exact ⟨i, hi, by rw [← Array.getElem?_toList, List.getElem?_eq_getElem h]⟩

/-- A valid step never uses an index at or past its own position. -/
private theorem ResolutionStep.usesAt_eq_zero_of_stepValid {F : CNF}
    {p : ResolutionProof} {t r : Nat}
    (h : ResolutionProof.stepValid F p t = true) (htr : t ≤ r)
    (s : ResolutionStep) (hs : p[t]? = some s) :
    ResolutionStep.usesAt s r = 0 := by
  unfold ResolutionProof.stepValid at h
  cases s with
  | leaf _ => rfl
  | resolve x j k c =>
      simp only [hs, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hji, hki⟩, -⟩, -⟩, -⟩ := h
      have hji' : j < t := of_decide_eq_true hji
      have hki' : k < t := of_decide_eq_true hki
      have hjr : ¬ j = r := by omega
      have hkr : ¬ k = r := by omega
      simp only [ResolutionStep.usesAt]
      rw [ite_eq_right hjr, ite_eq_right hkr]

/-- Parent-slot uses vanish at and past the last position when every step is
valid. -/
private theorem ResolutionProof.useCount_eq_zero_of_valid {F : CNF}
    {p : ResolutionProof} {r : Nat}
    (hall : ∀ t, t < p.size → ResolutionProof.stepValid F p t = true)
    (hr : p.size - 1 ≤ r) :
    ResolutionProof.useCount p r = 0 := by
  unfold ResolutionProof.useCount
  rw [← Array.foldl_toList]
  refine ResolutionProof.foldl_const_zero_list _ _ _ ?_
  intro s hs
  obtain ⟨t, ht, hts⟩ := ResolutionProof.step_of_mem_toList hs
  exact ResolutionStep.usesAt_eq_zero_of_stepValid (hall t ht) (by omega) s hts

/-- A shifted proof never uses positions below the shift amount. -/
private theorem ResolutionProof.useCount_map_shift_zero (q : ResolutionProof)
    (m i : Nat) (hi : i < m) :
    ResolutionProof.useCount (Array.map (ResolutionStep.shift m) q) i = 0 := by
  simp only [ResolutionProof.useCount, Array.foldl_map]
  rw [← Array.foldl_toList]
  refine ResolutionProof.foldl_const_zero_list _ _ _ ?_
  intro s hs
  cases s with
  | leaf _ => rfl
  | resolve y u v c =>
      have h1 : ¬ u + m = i := by omega
      have h2 : ¬ v + m = i := by omega
      simp only [ResolutionStep.shift, ResolutionStep.usesAt]
      rw [ite_eq_right h1, ite_eq_right h2]

/-- A resolve step with both slots apart from `i` never uses `i`. -/
private theorem ResolutionStep.usesAt_resolve_eq (x a b i : Nat)
    (c : CNFClause) (ha : ¬ a = i) (hb : ¬ b = i) :
    ResolutionStep.usesAt (.resolve x a b c) i = 0 := by
  simp only [ResolutionStep.usesAt]
  rw [ite_eq_right ha, ite_eq_right hb]

/-- A resolve step uses `i` once when exactly its left slot is `i`. -/
private theorem ResolutionStep.usesAt_resolve_left (x a b i : Nat)
    (c : CNFClause) (ha : a = i) (hb : ¬ b = i) :
    ResolutionStep.usesAt (.resolve x a b c) i = 1 := by
  simp only [ResolutionStep.usesAt]
  rw [ite_eq_left ha, ite_eq_right hb]

/-- A resolve step uses `i` once when exactly its right slot is `i`. -/
private theorem ResolutionStep.usesAt_resolve_right (x a b i : Nat)
    (c : CNFClause) (ha : ¬ a = i) (hb : b = i) :
    ResolutionStep.usesAt (.resolve x a b c) i = 1 := by
  simp only [ResolutionStep.usesAt]
  rw [ite_eq_right ha, ite_eq_left hb]

/-- A resolve-node encoding is tree-like when both subtree encodings are. -/
private theorem ResolutionProof.treeLike_toProof_resolve {φ : CNF} {x : Nat}
    {C D : CNFClause} {hC : TreeDerivation φ C} {hD : TreeDerivation φ D}
    {hxC : (x, true) ∈ C} {hxD : (x, false) ∈ D}
    (ihC : ResolutionProof.TreeLike hC.toProof)
    (ihD : ResolutionProof.TreeLike hD.toProof) :
    ResolutionProof.TreeLike
      (TreeDerivation.resolve x hC hD hxC hxD).toProof := by
  unfold ResolutionProof.TreeLike
  intro i hi
  simp only [TreeDerivation.toProof] at hi ⊢
  set A := hC.toProof with hAdef
  set B := hD.toProof with hBdef
  set P := A ++ Array.map (ResolutionStep.shift A.size) B with hPdef
  set s := ResolutionStep.resolve x (A.size - 1) (A.size + B.size - 1)
    (CNFClause.resolvent x C D) with hsdef
  have ha : 0 < A.size := by
    have h := TreeDerivation.size_pos hC
    rw [hAdef, TreeDerivation.toProof_size]
    exact h
  have hb : 0 < B.size := by
    have h := TreeDerivation.size_pos hD
    rw [hBdef, TreeDerivation.toProof_size]
    exact h
  have hPsize : P.size = A.size + B.size := by
    simp only [hPdef, Array.size_append, Array.size_map]
  have hEsize : (P.push s).size = A.size + B.size + 1 := by
    simp only [Array.size_push, hPsize]
  rw [hEsize] at hi
  have hi' : i < A.size + B.size := by omega
  have chkC : ResolutionProof.check φ hC.toProof C = true :=
    TreeDerivation.check_toProof hC
  have chkD : ResolutionProof.check φ hD.toProof D = true :=
    TreeDerivation.check_toProof hD
  have hallA : ∀ t, t < A.size → ResolutionProof.stepValid φ A t = true :=
    fun t ht => ResolutionProof.stepValid_of_check chkC t ht
  have hallB : ∀ t, t < B.size → ResolutionProof.stepValid φ B t = true :=
    fun t ht => ResolutionProof.stepValid_of_check chkD t ht
  have hpush : ResolutionProof.useCount (P.push s) i =
      ResolutionProof.useCount P i + ResolutionStep.usesAt s i :=
    ResolutionProof.useCount_push P s i
  have happ : ResolutionProof.useCount P i =
      ResolutionProof.useCount A i +
        ResolutionProof.useCount (Array.map (ResolutionStep.shift A.size) B)
          i := by
    rw [hPdef]
    exact ResolutionProof.useCount_append A _ i
  rw [hpush, happ]
  by_cases hiA : i < A.size
  · by_cases hiA' : i < A.size - 1
    · have h1 : ResolutionProof.useCount A i = 1 := ihC i hiA'
      have hmap0 : ResolutionProof.useCount
          (Array.map (ResolutionStep.shift A.size) B) i = 0 :=
        ResolutionProof.useCount_map_shift_zero B A.size i hiA
      have hs0 : ResolutionStep.usesAt s i = 0 := by
        rw [hsdef]
        exact ResolutionStep.usesAt_resolve_eq _ _ _ _ _
          (by omega) (by omega)
      rw [h1, hmap0, hs0]
    · have hiEq : i = A.size - 1 := by omega
      subst hiEq
      have h0 : ResolutionProof.useCount A (A.size - 1) = 0 :=
        ResolutionProof.useCount_eq_zero_of_valid hallA (by omega)
      have hmap0 : ResolutionProof.useCount
          (Array.map (ResolutionStep.shift A.size) B) (A.size - 1) = 0 :=
        ResolutionProof.useCount_map_shift_zero B A.size (A.size - 1)
          (by omega)
      have hs1 : ResolutionStep.usesAt s (A.size - 1) = 1 := by
        rw [hsdef]
        exact ResolutionStep.usesAt_resolve_left _ _ _ _ _ rfl
          (by omega)
      rw [h0, hmap0, hs1]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (by omega : A.size ≤ i)
    have hj : j < B.size := by omega
    by_cases hj' : j < B.size - 1
    · have h0 : ResolutionProof.useCount A (A.size + j) = 0 :=
        ResolutionProof.useCount_eq_zero_of_valid hallA (by omega)
      have hmap : ResolutionProof.useCount
          (Array.map (ResolutionStep.shift A.size) B) (A.size + j) =
          ResolutionProof.useCount B j :=
        ResolutionProof.useCount_map_shift B A.size j
      have hBj : ResolutionProof.useCount B j = 1 := ihD j hj'
      have hs0 : ResolutionStep.usesAt s (A.size + j) = 0 := by
        rw [hsdef]
        exact ResolutionStep.usesAt_resolve_eq _ _ _ _ _
          (by omega) (by omega)
      rw [h0, hmap, hBj, hs0]
    · have hjEq : j = B.size - 1 := by omega
      subst hjEq
      have h0 : ResolutionProof.useCount A (A.size + (B.size - 1)) = 0 :=
        ResolutionProof.useCount_eq_zero_of_valid hallA (by omega)
      have hmap : ResolutionProof.useCount
          (Array.map (ResolutionStep.shift A.size) B) (A.size + (B.size - 1)) =
          ResolutionProof.useCount B (B.size - 1) :=
        ResolutionProof.useCount_map_shift B A.size (B.size - 1)
      have hB0 : ResolutionProof.useCount B (B.size - 1) = 0 :=
        ResolutionProof.useCount_eq_zero_of_valid hallB (by omega)
      have hEq : A.size + (B.size - 1) = A.size + B.size - 1 := by omega
      have hs1 : ResolutionStep.usesAt s (A.size + (B.size - 1)) = 1 := by
        rw [hsdef, hEq]
        exact ResolutionStep.usesAt_resolve_right _ _ _ _ _
          (by omega) rfl
      rw [h0, hmap, hB0, hs1]

/-- The tree encoder produces a tree-like proof: every non-last position
occurs in exactly one parent slot. -/
theorem TreeDerivation.toProof_treeLike {φ : CNF} {C : CNFClause}
    (d : TreeDerivation φ C) : ResolutionProof.TreeLike d.toProof := by
  induction d with
  | ax _ =>
      unfold ResolutionProof.TreeLike
      intro i hi
      rw [TreeDerivation.toProof_size] at hi
      simp only [TreeDerivation.size] at hi
      omega
  | resolve _ _ _ _ _ ihC ihD =>
      exact ResolutionProof.treeLike_toProof_resolve ihC ihD

/-- Every derivable clause has a checked proof. -/
theorem ResolutionProof.completeness {F : CNF} {C : CNFClause}
    (h : F.ResolutionDerivable C) :
    ∃ p : ResolutionProof, ResolutionProof.check F p C = true := by
  obtain ⟨d⟩ := TreeDerivation.ofDerivable h
  exact ⟨d.toProof, TreeDerivation.check_toProof d⟩

/-- Subtree node count at position `i`: a leaf step or an out-of-range index
counts `1`; a resolve step with smaller parents counts `1` plus the counts of
its children. A resolve step with a non-smaller parent is invalid data and its
value `1` is a don't-care default, as is the out-of-range value `1`. -/
def ResolutionProof.subSize (p : ResolutionProof) (i : Nat) : Nat :=
  match p[i]? with
  | none => 1
  | some (.leaf _) => 1
  | some (.resolve _ j k _) =>
    if _ : j < i ∧ k < i then 1 + p.subSize j + p.subSize k else 1
termination_by i
decreasing_by all_goals omega

/-- Subtree occurrence width at position `i`: the stored clause length at `i`,
maxed (for a resolve step with smaller parents) with the widths of the two
children. Out of range, `clauseAt` defaults to `[]`, so the value is `0`. -/
def ResolutionProof.subWidth (p : ResolutionProof) (i : Nat) : Nat :=
  match p[i]? with
  | none => (p.clauseAt i).length
  | some (.leaf _) => (p.clauseAt i).length
  | some (.resolve _ j k _) =>
    if _ : j < i ∧ k < i then
      max (max (p.subWidth j) (p.subWidth k)) (p.clauseAt i).length
    else (p.clauseAt i).length
termination_by i
decreasing_by all_goals omega

/-- Unfold lemma for `subSize` at a leaf step. -/
private theorem ResolutionProof.subSize_leaf (p : ResolutionProof) (i : Nat)
    (c : CNFClause) (hp : p[i]? = some (.leaf c)) : p.subSize i = 1 := by
  unfold ResolutionProof.subSize
  simp only [hp]

/-- Unfold lemma for `subSize` at a resolve step with smaller parents. -/
private theorem ResolutionProof.subSize_resolve (p : ResolutionProof) (i : Nat)
    (x j k : Nat) (c : CNFClause) (hp : p[i]? = some (.resolve x j k c))
    (hj : j < i) (hk : k < i) :
    p.subSize i = 1 + p.subSize j + p.subSize k := by
  conv_lhs => unfold ResolutionProof.subSize
  simp only [hp, dite_eq_left (⟨hj, hk⟩ : j < i ∧ k < i)]

/-- Unfold lemma for `subWidth` at a leaf step. -/
private theorem ResolutionProof.subWidth_leaf (p : ResolutionProof) (i : Nat)
    (c : CNFClause) (hp : p[i]? = some (.leaf c)) :
    p.subWidth i = (p.clauseAt i).length := by
  unfold ResolutionProof.subWidth
  simp only [hp]

/-- Unfold lemma for `subWidth` at a resolve step with smaller parents. -/
private theorem ResolutionProof.subWidth_resolve (p : ResolutionProof) (i : Nat)
    (x j k : Nat) (c : CNFClause) (hp : p[i]? = some (.resolve x j k c))
    (hj : j < i) (hk : k < i) :
    p.subWidth i =
      max (max (p.subWidth j) (p.subWidth k)) (p.clauseAt i).length := by
  conv_lhs => unfold ResolutionProof.subWidth
  simp only [hp, dite_eq_left (⟨hj, hk⟩ : j < i ∧ k < i)]

/-- Every position of a checked proof has a tree derivation of its stored
clause, with node count `p.subSize i` and occurrence width `p.subWidth i`. -/
theorem ResolutionProof.exists_treeDerivation_at {F : CNF} {p : ResolutionProof}
    {C : CNFClause} (hcheck : ResolutionProof.check F p C = true) (i : Nat)
    (hi : i < p.size) :
    ∃ d : TreeDerivation F (ResolutionProof.clauseAt p i),
      d.size = p.subSize i ∧ d.width = p.subWidth i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hv := ResolutionProof.stepValid_of_check hcheck i hi
    cases hp : p[i]? with
    | none =>
      unfold ResolutionProof.stepValid at hv
      simp [hp] at hv
    | some s =>
      revert hp
      cases s with
      | leaf c =>
        intro hp
        unfold ResolutionProof.stepValid at hv
        simp only [hp] at hv
        have hmem : c ∈ F := of_decide_eq_true hv
        have hci : ResolutionProof.clauseAt p i = c := by
          simp [ResolutionProof.clauseAt, ResolutionStep.clause, hp]
        rw [hci]
        refine ⟨TreeDerivation.ax hmem, ?_, ?_⟩
        · simp only [TreeDerivation.size]
          exact (ResolutionProof.subSize_leaf p i c hp).symm
        · simp only [TreeDerivation.width]
          rw [ResolutionProof.subWidth_leaf p i c hp, hci]
      | resolve x j k c =>
        intro hp
        unfold ResolutionProof.stepValid at hv
        simp only [hp, Bool.and_eq_true] at hv
        obtain ⟨⟨⟨⟨hji, hki⟩, hmem1⟩, hmem2⟩, heq⟩ := hv
        have hji' : j < i := of_decide_eq_true hji
        have hki' : k < i := of_decide_eq_true hki
        have hmem1' : (x, true) ∈ ResolutionProof.clauseAt p j :=
          of_decide_eq_true hmem1
        have hmem2' : (x, false) ∈ ResolutionProof.clauseAt p k :=
          of_decide_eq_true hmem2
        have heq' :
            c = CNFClause.resolvent x (ResolutionProof.clauseAt p j)
              (ResolutionProof.clauseAt p k) := of_decide_eq_true heq
        obtain ⟨dC, hdCsize, hdCwidth⟩ := ih j hji' (lt_trans hji' hi)
        obtain ⟨dD, hdDsize, hdDwidth⟩ := ih k hki' (lt_trans hki' hi)
        have hci : ResolutionProof.clauseAt p i = c := by
          simp [ResolutionProof.clauseAt, ResolutionStep.clause, hp]
        rw [hci, heq']
        refine ⟨TreeDerivation.resolve x dC dD hmem1' hmem2', ?_, ?_⟩
        · simp only [TreeDerivation.size, hdCsize, hdDsize,
            ResolutionProof.subSize_resolve p i x j k c hp hji' hki']
          omega
        · simp only [TreeDerivation.width, hdCwidth, hdDwidth,
            ResolutionProof.subWidth_resolve p i x j k c hp hji' hki',
            hci, heq']

/-- The step at position `i`, defaulting to an empty leaf past the end. -/
private def ResolutionProof.stepAt (p : ResolutionProof) (i : Nat) :
    ResolutionStep :=
  p[i]?.getD (.leaf [])

/-- The step at `i` is the stored step when `i` is in range. -/
private theorem ResolutionProof.stepAt_eq (p : ResolutionProof) (i : Nat)
    (s : ResolutionStep) (hp : p[i]? = some s) : p.stepAt i = s := by
  simp only [ResolutionProof.stepAt, hp, Option.getD_some]

/-- Folding an additive step function over a list equals the starting
accumulator plus the sum over positions of the function at each stored
step. -/
private theorem ResolutionProof.foldl_add_eq_sum_range
    (l : List ResolutionStep) (g : ResolutionStep → Nat) (d : ResolutionStep)
    (m : Nat) :
    List.foldl (fun n s => n + g s) m l =
      m + ∑ i ∈ Finset.range l.length, g ((l[i]?).getD d) := by
  induction l generalizing m with
  | nil => simp
  | cons s l ih =>
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (m + g s), Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ]
      have hget : (some s).getD d = s := rfl
      rw [hget]
      omega

/-- Parent-slot uses equal the sum over positions of the step uses at each
position. -/
private theorem ResolutionProof.useCount_eq_sum_range (p : ResolutionProof)
    (t : Nat) :
    p.useCount t = ∑ i ∈ Finset.range p.size,
      ResolutionStep.usesAt (p.stepAt i) t := by
  unfold ResolutionProof.useCount ResolutionProof.stepAt
  rw [← Array.foldl_toList]
  rw [ResolutionProof.foldl_add_eq_sum_range _ _ (.leaf []) _,
    Array.length_toList]
  simp only [zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Array.getElem?_toList]

/-- A sum of `f t` weighted by a point mass at `j` equals `f j`. -/
private theorem ResolutionProof.sum_mul_ite_eq (f : Nat → Nat) (n j : Nat)
    (hj : j < n) :
    ∑ t ∈ Finset.range n, f t * (if j = t then 1 else 0) = f j := by
  have h : ∀ t ∈ Finset.range n,
      f t * (if j = t then 1 else 0) = (if j = t then f t else 0) := by
    intro t _
    by_cases ht : j = t <;> simp [ht]
  calc ∑ t ∈ Finset.range n, f t * (if j = t then 1 else 0)
      = ∑ t ∈ Finset.range n, (if j = t then f t else 0) :=
        Finset.sum_congr rfl h
    _ = f j := Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_range.mpr hj)

/-- Subtree size at `i` equals one plus the use-weighted sum of subtree
sizes over all positions. -/
private theorem ResolutionProof.subSize_eq_one_add_sum {F : CNF}
    (p : ResolutionProof) (i : Nat) (hi : i < p.size)
    (hvall : ResolutionProof.stepValid F p i = true) :
    p.subSize i = 1 + ∑ t ∈ Finset.range p.size,
      p.subSize t * ResolutionStep.usesAt (p.stepAt i) t := by
  cases hp : p[i]? with
  | none =>
      exfalso
      rw [Array.getElem?_eq_none_iff] at hp
      omega
  | some s =>
      revert hp
      cases s with
      | leaf c =>
          intro hp
          have hsum : ∑ t ∈ Finset.range p.size,
              p.subSize t * ResolutionStep.usesAt (p.stepAt i) t = 0 := by
            apply Finset.sum_eq_zero
            intro t _
            rw [ResolutionProof.stepAt_eq p i _ hp]
            simp only [ResolutionStep.usesAt, mul_zero]
          rw [hsum, add_zero]
          exact ResolutionProof.subSize_leaf p i c hp
      | resolve x j k c =>
          intro hp
          have hjk : j < i ∧ k < i := by
            unfold ResolutionProof.stepValid at hvall
            simp only [hp, Bool.and_eq_true] at hvall
            exact ⟨of_decide_eq_true hvall.1.1.1.1,
              of_decide_eq_true hvall.1.1.1.2⟩
          obtain ⟨hj, hk⟩ := hjk
          have hsum : ∑ t ∈ Finset.range p.size,
                p.subSize t * ResolutionStep.usesAt (p.stepAt i) t
              = p.subSize j + p.subSize k := by
            rw [ResolutionProof.stepAt_eq p i _ hp]
            simp only [ResolutionStep.usesAt, mul_add,
              Finset.sum_add_distrib]
            rw [ResolutionProof.sum_mul_ite_eq _ _ _ (by omega : j < p.size),
              ResolutionProof.sum_mul_ite_eq _ _ _ (by omega : k < p.size)]
          rw [hsum]
          rw [ResolutionProof.subSize_resolve p i x j k c hp hj hk]
          omega

/-- In a checked tree-like proof, the subtree node count at the last position,
`p.subSize (p.size - 1)`, equals the number of steps `p.size`. -/
theorem ResolutionProof.subSize_last {F : CNF} {p : ResolutionProof}
    {C : CNFClause} (hcheck : ResolutionProof.check F p C = true)
    (htree : p.TreeLike) : p.subSize (p.size - 1) = p.size := by
  have hpos : 0 < p.size := by
    have h := hcheck
    unfold ResolutionProof.check at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.1.1
  have hn : p.size = p.size - 1 + 1 := by omega
  have hall : ∀ t, t < p.size → ResolutionProof.stepValid F p t = true :=
    fun t ht => ResolutionProof.stepValid_of_check hcheck t ht
  have hA : (∑ i ∈ Finset.range p.size, p.subSize i) = p.size +
      (∑ i ∈ Finset.range p.size, ∑ t ∈ Finset.range p.size,
        p.subSize t * ResolutionStep.usesAt (p.stepAt i) t) := by
    calc ∑ i ∈ Finset.range p.size, p.subSize i
        = ∑ i ∈ Finset.range p.size, (1 + ∑ t ∈ Finset.range p.size,
            p.subSize t * ResolutionStep.usesAt (p.stepAt i) t) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact ResolutionProof.subSize_eq_one_add_sum p i
            (Finset.mem_range.mp hi) (hall i (Finset.mem_range.mp hi))
      _ = (∑ _i ∈ Finset.range p.size, 1) +
            (∑ i ∈ Finset.range p.size, ∑ t ∈ Finset.range p.size,
              p.subSize t * ResolutionStep.usesAt (p.stepAt i) t) :=
          Finset.sum_add_distrib
      _ = p.size + (∑ i ∈ Finset.range p.size, ∑ t ∈ Finset.range p.size,
            p.subSize t * ResolutionStep.usesAt (p.stepAt i) t) := by
          have h1 : (∑ _i ∈ Finset.range p.size, 1) = p.size := by simp
          rw [h1]
  have hB : (∑ i ∈ Finset.range p.size, ∑ t ∈ Finset.range p.size,
        p.subSize t * ResolutionStep.usesAt (p.stepAt i) t)
      = ∑ t ∈ Finset.range p.size, p.subSize t * p.useCount t := by
    calc (∑ i ∈ Finset.range p.size, ∑ t ∈ Finset.range p.size,
            p.subSize t * ResolutionStep.usesAt (p.stepAt i) t)
        = ∑ t ∈ Finset.range p.size, ∑ i ∈ Finset.range p.size,
            p.subSize t * ResolutionStep.usesAt (p.stepAt i) t :=
          Finset.sum_comm
      _ = ∑ t ∈ Finset.range p.size, p.subSize t * p.useCount t := by
          apply Finset.sum_congr rfl
          intro t _
          rw [← Finset.mul_sum, ← ResolutionProof.useCount_eq_sum_range]
  have hC : (∑ t ∈ Finset.range p.size, p.subSize t * p.useCount t)
      = ∑ t ∈ Finset.range (p.size - 1), p.subSize t := by
    conv_lhs => rw [hn]
    rw [Finset.sum_range_succ]
    have hr0 : p.useCount (p.size - 1) = 0 :=
      ResolutionProof.useCount_eq_zero_of_valid hall le_rfl
    rw [hr0, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro t ht
    have h1 : p.useCount t = 1 := htree t (Finset.mem_range.mp ht)
    rw [h1, mul_one]
  have hSsplit : (∑ i ∈ Finset.range p.size, p.subSize i)
      = (∑ t ∈ Finset.range (p.size - 1), p.subSize t)
        + p.subSize (p.size - 1) := by
    conv_lhs => rw [hn]
    rw [Finset.sum_range_succ]
  omega

/-- Every stored clause length is bounded by the proof width. -/
private theorem ResolutionProof.clauseAt_length_le_width (p : ResolutionProof)
    (i : Nat) (hi : i < p.size) :
    (p.clauseAt i).length ≤ ResolutionProof.width p := by
  have hmono : ∀ (l : List ResolutionStep) (m : Nat),
      m ≤ List.foldl (fun m s => max m s.clause.length) m l := by
    intro l
    induction l with
    | nil =>
        intro m
        simp only [List.foldl_nil]
        omega
    | cons t l ih =>
        intro m
        simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_left m _) (ih _)
  have hmem : ∀ (l : List ResolutionStep) (m : Nat) (s : ResolutionStep),
      s ∈ l →
      s.clause.length ≤ List.foldl (fun m s => max m s.clause.length) m l := by
    intro l
    induction l with
    | nil =>
        intro _ s hs
        simp at hs
    | cons t l ih =>
        intro m s hs
        simp only [List.foldl_cons]
        cases List.mem_cons.mp hs with
        | inl heq =>
            subst heq
            exact Nat.le_trans (Nat.le_max_right m _) (hmono l _)
        | inr hmem' => exact ih _ s hmem'
  obtain ⟨s, hs⟩ : ∃ s, p[i]? = some s := by
    have hne : p[i]? ≠ none := by
      intro hcon
      rw [Array.getElem?_eq_none_iff] at hcon
      omega
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s, hs.symm⟩
  have hcl : p.clauseAt i = s.clause := by
    simp [ResolutionProof.clauseAt, ResolutionStep.clause, hs]
  have hmem' : s ∈ p.toList := by
    have hlen : i < p.toList.length := by
      rw [Array.length_toList]
      exact hi
    have h2 : p.toList[i]? = some s := by
      rw [Array.getElem?_toList]
      exact hs
    rw [List.getElem?_eq_getElem hlen] at h2
    rw [List.mem_iff_getElem]
    exact ⟨i, hlen, Option.some_inj.mp h2⟩
  have hle : s.clause.length ≤
      List.foldl (fun m s => max m s.clause.length) 0 p.toList :=
    hmem p.toList 0 s hmem'
  rw [hcl]
  unfold ResolutionProof.width
  rw [← Array.foldl_toList]
  exact hle

/-- Proof width is bounded by any uniform bound on stored clause lengths. -/
private theorem ResolutionProof.width_le_of_forall (p : ResolutionProof)
    (B : Nat) (hB : ∀ i, i < p.size → (p.clauseAt i).length ≤ B) :
    ResolutionProof.width p ≤ B := by
  have key : ∀ (l : List ResolutionStep) (m : Nat), m ≤ B →
      (∀ s ∈ l, s.clause.length ≤ B) →
      List.foldl (fun m s => max m s.clause.length) m l ≤ B := by
    intro l
    induction l with
    | nil =>
        intro m hm _
        simpa using hm
    | cons t l ih =>
        intro m hm hall
        simp only [List.foldl_cons]
        have ht : t.clause.length ≤ B := hall t List.mem_cons_self
        have hmax : max m t.clause.length ≤ B := Nat.max_le.mpr ⟨hm, ht⟩
        have hall' : ∀ s ∈ l, s.clause.length ≤ B := fun s hs =>
          hall s (List.mem_cons_of_mem t hs)
        exact ih _ hmax hall'
  have hall : ∀ s ∈ p.toList, s.clause.length ≤ B := by
    intro s hs
    obtain ⟨t, ht, hts⟩ := ResolutionProof.step_of_mem_toList hs
    have hcl : p.clauseAt t = s.clause := by
      simp [ResolutionProof.clauseAt, ResolutionStep.clause, hts]
    rw [← hcl]
    exact hB t ht
  unfold ResolutionProof.width
  rw [← Array.foldl_toList]
  exact key p.toList 0 (Nat.zero_le B) hall

/-- Every stored clause length is bounded by the subtree width at that index. -/
private theorem ResolutionProof.length_le_subWidth (p : ResolutionProof)
    (i : Nat) : (p.clauseAt i).length ≤ p.subWidth i := by
  cases hp : p[i]? with
  | none =>
      have heq : p.subWidth i = (p.clauseAt i).length := by
        unfold ResolutionProof.subWidth
        simp only [hp]
      omega
  | some s =>
      revert hp
      cases s with
      | leaf c =>
          intro hp
          rw [ResolutionProof.subWidth_leaf p i c hp]
      | resolve x j k c =>
          intro hp
          by_cases h : j < i ∧ k < i
          · obtain ⟨hj, hk⟩ := h
            rw [ResolutionProof.subWidth_resolve p i x j k c hp hj hk]
            omega
          · have heq : p.subWidth i = (p.clauseAt i).length := by
              conv_lhs => unfold ResolutionProof.subWidth
              simp only [hp, dite_eq_right h]
            rw [heq]

/-- Subtree width at an in-range index is bounded by the proof width. -/
private theorem ResolutionProof.subWidth_le_width (p : ResolutionProof)
    (i : Nat) (hi : i < p.size) :
    p.subWidth i ≤ ResolutionProof.width p := by
  revert hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro hi
      cases hp : p[i]? with
      | none =>
          exfalso
          rw [Array.getElem?_eq_none_iff] at hp
          omega
      | some s =>
          revert hp
          cases s with
          | leaf c =>
              intro hp
              rw [ResolutionProof.subWidth_leaf p i c hp]
              exact ResolutionProof.clauseAt_length_le_width p i hi
          | resolve x j k c =>
              intro hp
              by_cases h : j < i ∧ k < i
              · obtain ⟨hj, hk⟩ := h
                rw [ResolutionProof.subWidth_resolve p i x j k c hp hj hk]
                have hjw : p.subWidth j ≤ ResolutionProof.width p :=
                  ih j hj (lt_trans hj hi)
                have hkw : p.subWidth k ≤ ResolutionProof.width p :=
                  ih k hk (lt_trans hk hi)
                have hlen : (p.clauseAt i).length ≤ ResolutionProof.width p :=
                  ResolutionProof.clauseAt_length_le_width p i hi
                omega
              · have heq : p.subWidth i = (p.clauseAt i).length := by
                  conv_lhs => unfold ResolutionProof.subWidth
                  simp only [hp, dite_eq_right h]
                rw [heq]
                exact ResolutionProof.clauseAt_length_le_width p i hi

/-- A positive parent-use count yields a position whose step uses it. -/
private theorem ResolutionProof.exists_pos_usesAt_of_check {F : CNF}
    {p : ResolutionProof} {C : CNFClause}
    (hcheck : ResolutionProof.check F p C = true) (t : Nat)
    (ht : t < p.size - 1) :
    ∃ m, m < p.size ∧ 0 < ResolutionStep.usesAt (p.stepAt m) t := by
  have hsup : 0 < p.useCount t :=
    ResolutionProof.support_of_check hcheck t ht
  rw [ResolutionProof.useCount_eq_sum_range] at hsup
  by_contra hcon
  have hall0 : ∀ m ∈ Finset.range p.size,
      ResolutionStep.usesAt (p.stepAt m) t = 0 := by
    intro m hm
    have hm' : m < p.size := Finset.mem_range.mp hm
    by_contra hne
    apply hcon
    exact ⟨m, hm', by omega⟩
  have hzero : ∑ m ∈ Finset.range p.size,
      ResolutionStep.usesAt (p.stepAt m) t = 0 :=
    Finset.sum_eq_zero hall0
  omega

/-- A used position is a parent slot of some resolve step. -/
private theorem ResolutionProof.exists_parent_resolve_of_check {F : CNF}
    {p : ResolutionProof} {C : CNFClause}
    (hcheck : ResolutionProof.check F p C = true) (t : Nat)
    (ht : t < p.size - 1) :
    ∃ m x j k c, m < p.size ∧ p[m]? = some (.resolve x j k c) ∧
      (j = t ∨ k = t) := by
  obtain ⟨m, hm, hpos⟩ :=
    ResolutionProof.exists_pos_usesAt_of_check hcheck t ht
  obtain ⟨s, hs⟩ : ∃ s, p[m]? = some s := by
    have hne : p[m]? ≠ none := by
      intro hcon
      rw [Array.getElem?_eq_none_iff] at hcon
      omega
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s, hs.symm⟩
  have hstep : p.stepAt m = s := ResolutionProof.stepAt_eq p m s hs
  rw [hstep] at hpos
  cases s with
  | leaf _ =>
      simp only [ResolutionStep.usesAt] at hpos
      omega
  | resolve x j k c =>
      simp only [ResolutionStep.usesAt] at hpos
      by_cases hj : j = t
      · exact ⟨m, x, j, k, c, hm, hs, Or.inl hj⟩
      · by_cases hk : k = t
        · exact ⟨m, x, j, k, c, hm, hs, Or.inr hk⟩
        · simp [hj, hk] at hpos

/-- Every subtree width is bounded by the root subtree width in a checked
proof. -/
private theorem ResolutionProof.subWidth_le_subWidth_last_of_check {F : CNF}
    {p : ResolutionProof} {C : CNFClause}
    (hcheck : ResolutionProof.check F p C = true) (d : Nat) :
    ∀ t, t < p.size → p.size - 1 - t ≤ d →
      p.subWidth t ≤ p.subWidth (p.size - 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
      intro t ht hle
      by_cases heq : t = p.size - 1
      · subst heq
        exact le_rfl
      · have hpos : 0 < p.size := by
          have h := hcheck
          unfold ResolutionProof.check at h
          simp only [Bool.and_eq_true] at h
          exact of_decide_eq_true h.1.1.1
        have hlt : t < p.size - 1 := by omega
        obtain ⟨m, x, j, k, c, hm, hpm, hjk⟩ :=
          ResolutionProof.exists_parent_resolve_of_check hcheck t hlt
        have hval := ResolutionProof.stepValid_of_check hcheck m hm
        unfold ResolutionProof.stepValid at hval
        simp only [hpm, Bool.and_eq_true] at hval
        obtain ⟨⟨⟨⟨hjm, hkm⟩, -⟩, -⟩, -⟩ := hval
        have hjm' : j < m := of_decide_eq_true hjm
        have hkm' : k < m := of_decide_eq_true hkm
        have hsub : p.subWidth m =
            max (max (p.subWidth j) (p.subWidth k))
              (p.clauseAt m).length :=
          ResolutionProof.subWidth_resolve p m x j k c hpm hjm' hkm'
        have htm : t < m := by
          cases hjk with
          | inl h => omega
          | inr h => omega
        have hle2 : p.subWidth t ≤ p.subWidth m := by
          rw [hsub]
          cases hjk with
          | inl h =>
              rw [← h]
              exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
          | inr h =>
              rw [← h]
              exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
        have hdm : p.size - 1 - m < d := by omega
        have ihm : p.subWidth m ≤ p.subWidth (p.size - 1) :=
          ih (p.size - 1 - m) hdm m hm le_rfl
        exact Nat.le_trans hle2 ihm

/-- The root subtree width equals the proof width in a checked proof. -/
theorem ResolutionProof.subWidth_last {F : CNF} {p : ResolutionProof}
    {C : CNFClause} (hcheck : ResolutionProof.check F p C = true) :
    p.subWidth (p.size - 1) = ResolutionProof.width p := by
  have hpos : 0 < p.size := by
    have h := hcheck
    unfold ResolutionProof.check at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.1.1
  have hlast : p.size - 1 < p.size := by omega
  apply le_antisymm
  · exact ResolutionProof.subWidth_le_width p (p.size - 1) hlast
  · apply ResolutionProof.width_le_of_forall p (p.subWidth (p.size - 1))
    intro i hi
    have h1 : (p.clauseAt i).length ≤ p.subWidth i :=
      ResolutionProof.length_le_subWidth p i
    have h2 : p.subWidth i ≤ p.subWidth (p.size - 1) :=
      ResolutionProof.subWidth_le_subWidth_last_of_check hcheck
        (p.size - 1 - i) i hi le_rfl
    exact Nat.le_trans h1 h2

/-- Checked tree-like proofs read back as tree derivations with matching node
count and occurrence width. -/
theorem ResolutionProof.exists_treeDerivation {F : CNF} {p : ResolutionProof}
    {C : CNFClause} (hcheck : ResolutionProof.check F p C = true)
    (htree : p.TreeLike) :
    ∃ d : TreeDerivation F C, d.size = p.size ∧ d.width = ResolutionProof.width p := by
  have hpos : 0 < p.size := by
    have h := hcheck
    unfold ResolutionProof.check at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.1.1
  have hlast : p.size - 1 < p.size := by omega
  have heq : ResolutionProof.clauseAt p (p.size - 1) = C := by
    have h := hcheck
    unfold ResolutionProof.check at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.2
  subst heq
  obtain ⟨d, hdsize, hdwidth⟩ :=
    ResolutionProof.exists_treeDerivation_at hcheck (p.size - 1) hlast
  exact ⟨d, hdsize.trans (ResolutionProof.subSize_last hcheck htree),
    hdwidth.trans (ResolutionProof.subWidth_last hcheck)⟩

end CNF
end LegacyPL
end Logic
end Cslib
