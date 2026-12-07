/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.MeetOverAllPaths
public import CSLibExt.Languages.StaticAnalysis.WorkList
public import Mathlib.Order.FixedPoints
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Reaching definitions analysis

A program is a control-flow graph whose nodes are statements: its edges form a transition system
with unit labels, as in `Cslib.StaticAnalysis.forwardMap`, its entry node has no predecessors and
is not an assignment, and each assignment node `X = E` is a *definition* of `X`. Only the
variable a node assigns matters to the analysis, so a graph records it as `assigned v : Option V`.

Reaching definitions analysis approximates, for every node `v`, the set of definitions that may
reach the point after `v`. It uses the powerset lattice of the definitions and the constraint
`[[v]] = (JOIN(v) ↓ X) ∪ {v}` for an assignment `v` to `X`, where `↓ X` removes every definition
of `X` and `JOIN(v)` is the union of `[[w]]` over the predecessors `w` of `v`, and
`[[v]] = JOIN(v)` for every other node. Its result is the least solution of these constraints.

## Main definitions

- `ReachingDefinitions.CFG`: a control-flow graph with an entry node and the variable each
  assignment node defines.
- `ReachingDefinitions.constraint`: the right-hand side of the constraint of a node.
- `ReachingDefinitions.reachingDefinitions`: the result of the analysis, the least solution.
- `ReachingDefinitions.Reaches`: a definition reaches the point after a node along a path that
  contains no other definition of its variable.

## Main results

- `ReachingDefinitions.isLeast_reachingDefinitions`: the result is the least solution.
- `ReachingDefinitions.constraint_eq_gen_union_diff_kill`: the constraint of a node is the
  transfer function `ℓ ↦ gen[v] ∪ (ℓ \ kill[v])` applied to the join of its predecessors.
- `ReachingDefinitions.mem_reachingDefinitions_of_reaches`: the analysis is a may analysis; every
  definition that reaches the point after a node along some path is in the result at that node.
- `ReachingDefinitions.workList_reachingDefinitions`: on a finite graph, the simple work-list
  algorithm computes the result.
- `ReachingDefinitions.isLUB_pathValues_reachingDefinitions`: on a finite graph whose nodes are
  all reachable from the entry, the result at a node is the union of the values of all paths
  from the entry to that node.

## References

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University,
  version of October 15, 2026, Section 5.7 (the lattice of assignments, `JOIN` over predecessors
  and the constraints) and Section 5.8 (forward and may analyses).
- A. C. Myers, *Reaching definitions and SSA*, lecture notes for CS 4120, Cornell University,
  2022: the definition of reaching, the equations
  `in[n] = ⋃ out[n']` over the predecessors `n'` and `out[n] = gen[n] ∪ (in[n] - kill[n])`, and
  the gen and kill table.
-/

@[expose] public section

namespace Cslib.StaticAnalysis.ReachingDefinitions

open Function Relation Cslib.Semantics.Rewriting

universe u v

/-- **Control-flow graph for reaching definitions.** A control-flow graph whose nodes `N` are
statements: its edges form a transition system `graph` with unit labels, its `entry` node has no
predecessors and is not an assignment, and `assigned v` is `some X` when node `v` is an
assignment `X = E` to the variable `X`, and `none` otherwise. Only the assigned variable of a
statement matters to reaching definitions analysis. (Møller and Schwartzbach, *Static Program
Analysis*, Section 5.7.) -/
structure CFG (N : Type u) (V : Type v) where
  /-- The edges of the control-flow graph. -/
  graph : LTS N Unit
  /-- The entry node. -/
  entry : N
  /-- The variable a node assigns, or `none` when the node is not an assignment. -/
  assigned : N → Option V
  /-- The entry node has no predecessors. -/
  entry_no_pred : ∀ p, ¬ graph.Tr p () entry
  /-- The entry node is not an assignment. -/
  entry_not_assignment : assigned entry = none

variable {N : Type u} {V : Type v} (G : CFG N V)

namespace CFG

/-- **Definitions of a program.** The definitions are the assignment nodes of the control-flow
graph; an assignment `X = E` is a definition of `X`. The analysis uses the powerset lattice
`Set G.Definition` of the definitions. (Møller and Schwartzbach, *Static Program Analysis*,
Section 5.7.) -/
abbrev Definition : Type u := {v : N // (G.assigned v).isSome}

end CFG

/-- **Removing the definitions of a variable.** `S ↓ X` removes from a set `S` of definitions
every definition of the variable `X`. (Møller and Schwartzbach, *Static Program Analysis*,
Section 5.7.) -/
def removeDefs (S : Set G.Definition) (X : V) : Set G.Definition :=
  {d | d ∈ S ∧ G.assigned d.1 ≠ some X}

@[simp] theorem mem_removeDefs {S : Set G.Definition} {X : V} {d : G.Definition} :
    d ∈ removeDefs G S X ↔ d ∈ S ∧ G.assigned d.1 ≠ some X :=
  Iff.rfl

/-- **Join over the predecessors.** `JOIN(v)` is the union of the values `x w` of all the
predecessors `w` of the node `v`; it is empty at a node without predecessors, such as the entry.
(Møller and Schwartzbach, *Static Program Analysis*, Section 5.7.) -/
def join (x : N → Set G.Definition) (v : N) : Set G.Definition :=
  ⋃ (w : N) (_ : G.graph.Tr w () v), x w

@[simp] theorem mem_join {x : N → Set G.Definition} {v : N} {d : G.Definition} :
    d ∈ join G x v ↔ ∃ w, G.graph.Tr w () v ∧ d ∈ x w := by
  simp [join]

/-- **Constraint of reaching definitions analysis.** The right-hand side of the constraint for
the node `v`: `(JOIN(v) ↓ X) ∪ {v}` when `v` is an assignment to `X`, and `JOIN(v)` for every
other node. (Møller and Schwartzbach, *Static Program Analysis*, Section 5.7.) -/
def constraint (x : N → Set G.Definition) (v : N) : Set G.Definition :=
  match hv : G.assigned v with
  | some X => removeDefs G (join G x v) X ∪ {⟨v, by simp [hv]⟩}
  | none => join G x v

theorem constraint_of_assigned {x : N → Set G.Definition} {v : N} {X : V}
    (hv : G.assigned v = some X) :
    constraint G x v = removeDefs G (join G x v) X ∪ {⟨v, by simp [hv]⟩} := by
  unfold constraint
  split
  · next Y hY =>
    have hXY : Y = X := Option.some_injective _ (hY.symm.trans hv)
    subst hXY
    rfl
  · next hY => simp [hv] at hY

theorem constraint_of_not_assigned {x : N → Set G.Definition} {v : N}
    (hv : G.assigned v = none) : constraint G x v = join G x v := by
  unfold constraint
  split
  · next Y hY => simp [hv] at hY
  · rfl

theorem join_mono {x y : N → Set G.Definition} (h : x ≤ y) (v : N) :
    join G x v ⊆ join G y v :=
  Set.iUnion₂_mono fun w _ => h w

theorem constraint_mono {x y : N → Set G.Definition} (h : x ≤ y) (v : N) :
    constraint G x v ⊆ constraint G y v := by
  cases hv : G.assigned v with
  | none =>
    rw [constraint_of_not_assigned G hv, constraint_of_not_assigned G hv]
    exact join_mono G h v
  | some X =>
    rw [constraint_of_assigned G hv, constraint_of_assigned G hv]
    exact Set.union_subset_union_left _ fun d hd => ⟨join_mono G h v hd.1, hd.2⟩

/-- **Constraint map of reaching definitions analysis.** The monotone map sending an assignment
`x` of a set of definitions to every node to the right-hand sides of the constraints of all the
nodes. Its fixed points are the solutions of the constraints. (Møller and Schwartzbach, *Static
Program Analysis*, Section 5.7.) -/
def constraintMap : (N → Set G.Definition) →o (N → Set G.Definition) where
  toFun x v := constraint G x v
  monotone' _ _ h v := constraint_mono G h v

/-- **Reaching definitions analysis.** For a control-flow graph `G`, the result of reaching
definitions analysis is the least solution of the constraints: the least `x` such that, for every
node `v`, `x v = (JOIN(v) ↓ X) ∪ {v}` when `v` is an assignment to `X` and `x v = JOIN(v)`
otherwise, where `JOIN(v)` is the union of `x w` over the predecessors `w` of `v`. The value at
`v` approximates the set of definitions that may reach the point after `v`. (Møller and
Schwartzbach, *Static Program Analysis*, Sections 5.7 and 5.8.) -/
def reachingDefinitions : N → Set G.Definition :=
  OrderHom.lfp (constraintMap G)

/-- **The result of reaching definitions analysis is the least solution.** The result is a
solution of the constraints, `x v = constraint x v` at every node, and lies below every other
solution. (Møller and Schwartzbach, *Static Program Analysis*, Section 5.7.) -/
theorem isLeast_reachingDefinitions :
    IsLeast {x : N → Set G.Definition | ∀ v, x v = constraint G x v}
      (reachingDefinitions G) := by
  refine ⟨fun v => (congrFun (OrderHom.map_lfp (constraintMap G)) v).symm, fun x hx => ?_⟩
  exact OrderHom.lfp_le_fixed _ (funext fun v => (hx v).symm)

theorem reachingDefinitions_eq (v : N) :
    reachingDefinitions G v = constraint G (reachingDefinitions G) v :=
  (isLeast_reachingDefinitions G).1 v

/-- **Nothing reaches the entry.** At the entry node, which has no predecessors and is not an
assignment, the result of reaching definitions analysis is empty. -/
theorem reachingDefinitions_entry : reachingDefinitions G G.entry = ∅ := by
  rw [reachingDefinitions_eq, constraint_of_not_assigned G G.entry_not_assignment]
  simp [join, G.entry_no_pred]

/-- **Generated definitions.** `gen[v]` is `{v}` when `v` is an assignment and empty otherwise,
since only an assignment node is a definition. (Myers, *Reaching definitions and SSA*, the gen
and kill table.) -/
def gen (v : N) : Set G.Definition := {d | d.1 = v}

/-- **Killed definitions.** `kill[v]` is the set of all the definitions of `X` when `v` is an
assignment to `X`, and empty otherwise. (Myers, *Reaching definitions and SSA*, the gen and kill
table.) -/
def kill (v : N) : Set G.Definition := {d | ∃ X, G.assigned v = some X ∧ G.assigned d.1 = some X}

@[simp] theorem mem_gen {v : N} {d : G.Definition} : d ∈ gen G v ↔ d.1 = v :=
  Iff.rfl

@[simp] theorem mem_kill {v : N} {d : G.Definition} :
    d ∈ kill G v ↔ ∃ X, G.assigned v = some X ∧ G.assigned d.1 = some X :=
  Iff.rfl

theorem gen_eq_empty {v : N} (hv : G.assigned v = none) : gen G v = ∅ := by
  ext d
  simp only [gen, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro rfl
  have := d.2
  simp [hv] at this

theorem kill_eq_empty {v : N} (hv : G.assigned v = none) : kill G v = ∅ := by
  ext d
  simp [kill, hv]

/-- **Gen and kill form of the constraints.** For every node `v`, the right-hand side of the
constraint of `v` is the transfer function `ℓ ↦ gen[v] ∪ (ℓ \ kill[v])` applied to `JOIN(v)`,
matching the equations `in[v] = ⋃ out[w]` over the predecessors `w` of `v` and
`out[v] = gen[v] ∪ (in[v] - kill[v])`. (Møller and Schwartzbach, *Static Program Analysis*,
Section 5.7; Myers, *Reaching definitions and SSA*.) -/
theorem constraint_eq_gen_union_diff_kill (x : N → Set G.Definition) (v : N) :
    constraint G x v = gen G v ∪ (join G x v \ kill G v) := by
  cases hv : G.assigned v with
  | none =>
    rw [constraint_of_not_assigned G hv, gen_eq_empty G hv, kill_eq_empty G hv]
    simp
  | some X =>
    rw [constraint_of_assigned G hv]
    ext d
    simp only [removeDefs, gen, kill, hv, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff,
      Option.some.injEq, exists_eq_left']
    constructor
    · rintro (h | rfl)
      · exact Or.inr ⟨h.1, h.2⟩
      · exact Or.inl rfl
    · rintro (h | h)
      · exact Or.inr (Subtype.ext h)
      · exact Or.inl ⟨h.1, h.2⟩

/-- **A definition reaches a node.** The definition `d` of a variable `X` reaches the point after
the node `v` if some path in the control-flow graph from `d` to `v` contains no other definition
of `X`: every node of the path is `d` itself or does not assign `X`. The path may revisit nodes,
and need not start at the entry. (Myers, *Reaching definitions and SSA*.) -/
def Reaches (d : G.Definition) (v : N) : Prop :=
  ∃ (ss : ℕ → N) (k : ℕ), ss 0 = d.1 ∧ ss k = v ∧ G.graph.FiniteRun ss k ∧
    ∀ i ≤ k, ss i = d.1 ∨ G.assigned (ss i) ≠ G.assigned d.1

theorem mem_constraint_self {x : N → Set G.Definition} (d : G.Definition) :
    d ∈ constraint G x d.1 := by
  obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp d.2
  rw [constraint_of_assigned G hX]
  exact Or.inr rfl

theorem mem_constraint_of_mem_join {x : N → Set G.Definition} {d : G.Definition} {v : N}
    (hd : d ∈ join G x v) (hv : v = d.1 ∨ G.assigned v ≠ G.assigned d.1) :
    d ∈ constraint G x v := by
  rcases hv with rfl | hv
  · exact mem_constraint_self G d
  cases hX : G.assigned v with
  | none => rwa [constraint_of_not_assigned G hX]
  | some X =>
    rw [constraint_of_assigned G hX]
    exact Or.inl ⟨hd, fun h => hv (hX.trans h.symm)⟩

/-- **Every solution contains the reaching definitions.** If a definition `d` reaches the point
after a node `v`, then `d ∈ x v` for every solution `x` of the constraints. -/
theorem mem_of_reaches {x : N → Set G.Definition} (hx : ∀ v, x v = constraint G x v)
    {d : G.Definition} {v : N} (h : Reaches G d v) : d ∈ x v := by
  obtain ⟨ss, k, h0, hk, hrun, hpath⟩ := h
  subst hk
  induction k with
  | zero =>
    rw [hx, h0]
    exact mem_constraint_self G d
  | succ k ih =>
    have hprev : d ∈ x (ss k) :=
      ih (LTS.finiteRun_mono hrun k.le_succ) fun i hi => hpath i (by omega)
    obtain ⟨⟨⟩, he⟩ := hrun k k.lt_succ_self
    rw [hx]
    exact mem_constraint_of_mem_join G (Set.mem_iUnion₂.mpr ⟨ss k, he, hprev⟩)
      (hpath (k + 1) le_rfl)

/-- **Reaching definitions analysis is a may analysis.** If a definition `d` reaches the point
after a node `v`, that is, some path from `d` to `v` contains no other definition of the variable
that `d` defines, then `d` belongs to the result of the analysis at `v`. The computed sets may be
too large, but they contain every definition that reaches the point along some path. This holds
for every definition, whether or not the entry reaches it. (Møller and Schwartzbach, *Static
Program Analysis*, Section 5.8; Myers, *Reaching definitions and SSA*.) -/
theorem mem_reachingDefinitions_of_reaches {d : G.Definition} {v : N} (h : Reaches G d v) :
    d ∈ reachingDefinitions G v :=
  mem_of_reaches G (isLeast_reachingDefinitions G).1 h

/-- **Gen and kill transfer function.** The transfer function `ℓ ↦ gen[v] ∪ (ℓ \ kill[v])` of
the node `v`, as a monotone map on the powerset lattice of the definitions. (Myers, *Reaching
definitions and SSA*.) -/
def transfer (v : N) : Set G.Definition →o Set G.Definition where
  toFun ℓ := gen G v ∪ (ℓ \ kill G v)
  monotone' _ _ h := Set.union_subset_union_right _ (Set.sdiff_subset_sdiff_left h)

theorem transfer_sup (v : N) (ℓ ℓ' : Set G.Definition) :
    transfer G v (ℓ ⊔ ℓ') = transfer G v ℓ ⊔ transfer G v ℓ' := by
  ext d
  change d ∈ gen G v ∪ ((ℓ ∪ ℓ') \ kill G v) ↔
    d ∈ (gen G v ∪ (ℓ \ kill G v)) ∪ (gen G v ∪ (ℓ' \ kill G v))
  simp only [Set.mem_union, Set.mem_sdiff]
  tauto

section Finite

instance [Finite N] : Finite G.Definition := Subtype.finite

variable [Fintype N]

theorem join_eq_biUnion_predecessors (x : N → Set G.Definition) (v : N) :
    join G x v = ⋃ w ∈ predecessors G.graph v, x w := by
  simp [join]

/-- **Successors of a node.** The finite set of nodes `w` with an edge from `v` to `w`: the nodes
whose constraints read the value of `v`, the dependencies of `v` in the work-list algorithm of a
forward analysis. (Møller and Schwartzbach, *Static Program Analysis*, Section 5.8.) -/
noncomputable def successors (v : N) : Finset N := by
  classical
  exact Finset.univ.filter (fun w => G.graph.Tr v () w)

theorem mem_successors {v w : N} : w ∈ successors G v ↔ G.graph.Tr v () w := by
  classical
  simp [successors]

theorem constraint_update_of_not_mem_successors {i j : N} (hj : j ∉ successors G i)
    [DecidableEq N] (x : N → Set G.Definition) (a : Set G.Definition) :
    constraint G (Function.update x i a) j = constraint G x j := by
  have hjoin : join G (Function.update x i a) j = join G x j := by
    refine Set.iUnion₂_congr fun w hw => ?_
    have hwi : w ≠ i := fun h => hj ((mem_successors G).mpr (h ▸ hw))
    simp [Function.update_of_ne hwi]
  cases hv : G.assigned j with
  | none => rw [constraint_of_not_assigned G hv, constraint_of_not_assigned G hv, hjoin]
  | some X => rw [constraint_of_assigned G hv, constraint_of_assigned G hv, hjoin]


/-- **The work-list algorithm computes reaching definitions.** On a control-flow graph with
finitely many nodes, run the simple work-list algorithm on the constraint map of reaching
definitions analysis, starting from the empty sets with every node in the work-list, and adding
the successors of a node to the work-list when its value changes. Whatever node each iteration
removes, every run is finite, and every run that cannot continue ends with an empty work-list
and the result of reaching definitions analysis. (Møller and Schwartzbach, *Static Program
Analysis*, Sections 5.3 and 5.8.) -/
theorem workList_reachingDefinitions [DecidableEq N] :
    SN (WorkList.Step (constraintMap G) (successors G)) (⊥, Finset.univ) ∧
      ∀ s, NormalForm (WorkList.Step (constraintMap G) (successors G)) (⊥, Finset.univ) s →
        s.2 = ∅ ∧ s.1 = reachingDefinitions G := by
  obtain ⟨hsn, hnf⟩ := WorkList.sn_and_isLeast_fixedPoints (constraintMap G) (successors G)
    fun i j hj x a => constraint_update_of_not_mem_successors G hj x a
  refine ⟨hsn, fun s hs => ⟨(hnf s hs).1, ?_⟩⟩
  exact (hnf s hs).2.unique (OrderHom.isLeast_lfp (constraintMap G))

theorem constraintMap_eq_forwardMap (hreach : ∀ n, G.graph.CanReach G.entry n) :
    constraintMap G = forwardMap G.graph G.entry (transfer G) ∅ hreach := by
  refine OrderHom.ext _ _ (funext fun x => funext fun v => ?_)
  change constraint G x v = _
  rw [constraint_eq_gen_union_diff_kill]
  by_cases hv : v = G.entry
  · subst hv
    rw [forwardMap_entry]
    change gen G G.entry ∪ (join G x G.entry \ kill G G.entry) =
      gen G G.entry ∪ ((∅ : Set G.Definition) \ kill G G.entry)
    simp [join, G.entry_no_pred]
  · rw [forwardMap_of_ne _ _ hreach x hv, join_eq_biUnion_predecessors, Finset.sup'_eq_sup,
      Finset.sup_set_eq_biUnion]
    rfl

end Finite

/-- **Reaching definitions as the union over all paths.** On a control-flow graph with finitely
many nodes, all reachable from the entry, the result of reaching definitions analysis at a node
`v` is the least upper bound, that is the union, of the values of all finite paths from the entry
to `v`, where a path applies the gen and kill transfer functions of all its nodes, the entry
included, to the empty set. This is the meet-over-all-paths solution of the analysis, as its
transfer functions preserve unions. (Myers, *Reaching definitions and SSA*.) -/
theorem isLUB_pathValues_reachingDefinitions [Finite N] (hreach : ∀ n, G.graph.CanReach G.entry n)
    (v : N) :
    IsLUB (pathValues G.graph G.entry (fun j ℓ => transfer G j ℓ) ∅ v)
      (reachingDefinitions G v) := by
  have : Fintype N := Fintype.ofFinite N
  obtain ⟨mfp, mop, hmfp, hmop, -, heq⟩ :=
    meet_over_all_paths_le_fixed_point G.graph G.entry (transfer G) ∅ G.entry_no_pred hreach
  have hfix : mfp = reachingDefinitions G := by
    refine hmfp.unique ?_
    rw [← constraintMap_eq_forwardMap G hreach]
    exact OrderHom.isLeast_lfp (constraintMap G)
  rw [← hfix, ← heq (fun n x y => transfer_sup G n x y)]
  exact hmop v

end Cslib.StaticAnalysis.ReachingDefinitions
