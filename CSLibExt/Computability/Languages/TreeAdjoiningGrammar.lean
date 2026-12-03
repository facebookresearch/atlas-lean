/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Language
public import Mathlib.Logic.Relation
public import Mathlib.Data.Set.Finite.Basic

/-!
# Tree-adjoining grammars

A grammar rewrites finite ordered trees. Substitution fills a marked frontier node
with an initial tree. Adjunction inserts an auxiliary tree at an interior node and
reattaches the displaced subtree at the auxiliary tree's unique foot. Local constraints
can allow a specified set of auxiliaries or require one of them. Only completed
start-rooted derivations contribute terminal words to the language.

The elementary tree shapes, local constraints, and derivation semantics follow
[Vijay-Shanker and Joshi, §2–2.1](https://aclanthology.org/P85-1011/) and
[Schabes and Joshi, §1, §3.4, and §4.1](https://aclanthology.org/P88-1032/).
-/

@[expose] public section

namespace Cslib.Language.TAG

/-- Local restrictions on adjunction, indexed by elementary auxiliary tree names. -/
inductive Constraint (I : Type*) where
  /-- Any matching auxiliary is allowed; adjunction is optional. -/
  | unrestricted
  /-- Only names in the given set are allowed; adjunction is optional. -/
  | selective (allowed : Set I)
  /-- A matching auxiliary with a name in the given set must be adjoined. -/
  | obligatory (allowed : Set I)

namespace Constraint

variable {I : Type*}

/-- The constraint that forbids all adjunction. -/
def none : Constraint I := selective ∅

/-- An auxiliary of name `i` meets the local selection constraint. -/
def Allows : Constraint I → I → Prop
  | .unrestricted, _ => True
  | .selective s, i | .obligatory s, i => i ∈ s

/-- A node can occur in a completed tree without any further adjunction at it. -/
def Discharged : Constraint I → Prop
  | .obligatory _ => False
  | _ => True

end Constraint

universe u v w

mutual

/-- An ordered tree. Branches always have at least one child. Frontier nodes are terminals,
empty-string leaves, marked nonterminals for substitution, or distinguished feet. -/
inductive Tree (T : Type u) (N : Type v) (I : Type w) where
  /-- A terminal frontier node. -/
  | terminal (label : T)
  /-- An empty-string frontier node, distinct from a terminal or a nonterminal marker. -/
  | epsilon
  /-- A marked nonterminal to be replaced by an initial tree. -/
  | substitution (label : N)
  /-- The site of reattachment in an auxiliary tree, with its own adjunction constraint. -/
  | foot (label : N) (constraint : Constraint I)
  /-- An interior nonterminal with its first child and the remaining ordered children. -/
  | branch (label : N) (constraint : Constraint I) (first : Tree T N I) (rest : Forest T N I)

/-- A finite list of children, in left-to-right order. -/
inductive Forest (T : Type u) (N : Type v) (I : Type w) where
  /-- No remaining children. -/
  | nil
  /-- One child followed by the remaining children. -/
  | cons (first : Tree T N I) (rest : Forest T N I)

end

variable {T N I : Type*}

/-- The label of the root of a tree that starts with an interior node. -/
def Tree.branchLabel : Tree T N I → Option N
  | .branch n _ _ _ => some n
  | _ => none

mutual

/-- The labels of foot nodes, in frontier order. -/
def Tree.feet : Tree T N I → List N
  | .foot n _ => [n]
  | .branch _ _ first rest => first.feet ++ rest.feet
  | _ => []

/-- The foot labels of a sequence of children in left-to-right order. -/
def Forest.feet : Forest T N I → List N
  | .nil => []
  | .cons first rest => first.feet ++ rest.feet

end

mutual

/-- Replace foot nodes by a tree selected using the foot's constraint. An auxiliary tree has
exactly one foot, so the displaced subtree is reattached once. -/
def Tree.fillFoot (reattach : Constraint I → Tree T N I) : Tree T N I → Tree T N I
  | .foot _ c => reattach c
  | .branch n c first rest => .branch n c (first.fillFoot reattach) (rest.fillFoot reattach)
  | t => t

/-- Replace foot nodes within a forest. -/
def Forest.fillFoot (reattach : Constraint I → Tree T N I) : Forest T N I → Forest T N I
  | .nil => .nil
  | .cons first rest => .cons (first.fillFoot reattach) (rest.fillFoot reattach)

end

mutual

/-- There are no pending substitutions, feet or obligatory adjunctions. -/
def Tree.Completed : Tree T N I → Prop
  | .terminal _ | .epsilon => True
  | .branch _ c first rest => c.Discharged ∧ first.Completed ∧ rest.Completed
  | _ => False

/-- Every child in the forest is completed. -/
def Forest.Completed : Forest T N I → Prop
  | .nil => True
  | .cons first rest => first.Completed ∧ rest.Completed

end

mutual

/-- The terminal frontier read from left to right. An empty-string leaf emits no symbol.
Use `Tree.Completed` to exclude pending nonterminal frontier markers. -/
def Tree.yield : Tree T N I → List T
  | .terminal a => [a]
  | .epsilon => []
  | .branch _ _ first rest => first.yield ++ rest.yield
  | _ => []

/-- The concatenation of the yields of the children in order. -/
def Forest.yield : Forest T N I → List T
  | .nil => []
  | .cons first rest => first.yield ++ rest.yield

end

mutual

/-- Every named auxiliary allowed by a constraint at a node of the tree exists in the grammar. -/
def Tree.ConstraintsWithin (names : Set I) : Tree T N I → Prop
  | .foot _ c => ∀ i, c.Allows i → i ∈ names ∨ c = .unrestricted
  | .branch _ c first rest =>
      (∀ i, c.Allows i → i ∈ names ∨ c = .unrestricted) ∧
        first.ConstraintsWithin names ∧ rest.ConstraintsWithin names
  | _ => True

/-- Every checked constraint in this forest refers to an auxiliary of the grammar. -/
def Forest.ConstraintsWithin (names : Set I) : Forest T N I → Prop
  | .nil => True
  | .cons first rest => first.ConstraintsWithin names ∧ rest.ConstraintsWithin names

end

/-- A tree-adjoining grammar over finite terminal and nonterminal alphabets. The two sorts of
labels are disjoint in the tree syntax. Auxiliaries are indexed so that constraints can name a
finite subset of them without mentioning trees recursively inside constraints. -/
structure Grammar (T N I : Type*) where
  /-- The terminal alphabet is finite. -/
  terminalFinite : Finite T
  /-- The nonterminal alphabet is finite. -/
  nonterminalFinite : Finite N
  /-- The start nonterminal. -/
  start : N
  /-- The finite set of elementary initial trees. -/
  initial : Set (Tree T N I)
  /-- The available elementary auxiliary trees, indexed by name. -/
  auxiliary : I → Option (Tree T N I)
  /-- There are finitely many initial trees. -/
  initialFinite : initial.Finite
  /-- There are finitely many auxiliary names in use. -/
  auxiliaryFinite : Set.Finite {i | (auxiliary i).isSome}
  /-- Initial trees have an interior root, and contain no feet. -/
  initialShape : ∀ t ∈ initial, t.branchLabel.isSome ∧ t.feet = []
  /-- Each auxiliary has exactly one foot, with the same label as its interior root. -/
  auxiliaryShape : ∀ i t, auxiliary i = some t → ∃ n, t.branchLabel = some n ∧ t.feet = [n]
  /-- Initial tree constraints refer only to the grammar's auxiliary names. -/
  initialConstraints : ∀ t ∈ initial, t.ConstraintsWithin {i | (auxiliary i).isSome}
  /-- Auxiliary tree constraints refer only to the grammar's auxiliary names. -/
  auxiliaryConstraints : ∀ i t, auxiliary i = some t →
    t.ConstraintsWithin {j | (auxiliary j).isSome}

namespace Grammar

variable (g : Grammar T N I)

/-- A rewrite at the root is either substitution at a marked node or an adjunction at an
interior node of the matching label. Adjunction uses the new root's constraint and gives
the displaced root the foot's constraint; the old constraint has been discharged. -/
inductive RootStep : Tree T N I → Tree T N I → Prop where
  | substitute {n t} (ht : t ∈ g.initial) (hn : t.branchLabel = some n) :
      RootStep (.substitution n) t
  | adjoin {n c first rest i t} (ht : g.auxiliary i = some t)
      (hn : t.branchLabel = some n) (hc : c.Allows i) :
      RootStep (.branch n c first rest) (t.fillFoot fun d => .branch n d first rest)

end Grammar

mutual

/-- Perform one local rewrite at any tree position. -/
inductive Tree.RewriteAt (r : Tree T N I → Tree T N I → Prop) : Tree T N I → Tree T N I → Prop where
  | root {s t} : r s t → Tree.RewriteAt r s t
  | first {n c s t rest} : Tree.RewriteAt r s t →
      Tree.RewriteAt r (.branch n c s rest) (.branch n c t rest)
  | rest {n c first ss ts} : Forest.RewriteAt r ss ts →
      Tree.RewriteAt r (.branch n c first ss) (.branch n c first ts)

/-- Perform one local rewrite in exactly one member of an ordered forest. -/
inductive Forest.RewriteAt (r : Tree T N I → Tree T N I → Prop) :
    Forest T N I → Forest T N I → Prop where
  | first {s t rest} : Tree.RewriteAt r s t → Forest.RewriteAt r (.cons s rest) (.cons t rest)
  | rest {first ss ts} : Forest.RewriteAt r ss ts →
      Forest.RewriteAt r (.cons first ss) (.cons first ts)

end

namespace Grammar

variable (g : Grammar T N I)

/-- A single substitution or adjunction, anywhere in a tree. -/
abbrev Step : Tree T N I → Tree T N I → Prop := Tree.RewriteAt g.RootStep

/-- Zero or more substitutions and adjunctions. -/
def Derives : Tree T N I → Tree T N I → Prop := Relation.ReflTransGen g.Step

/-- The completed trees reachable from a start-rooted elementary initial tree. -/
def treeSet : Set (Tree T N I) :=
  {t | t.Completed ∧ ∃ s ∈ g.initial, s.branchLabel = some g.start ∧ g.Derives s t}

/-- The yield language of a tree-adjoining grammar. -/
def language : _root_.Language T := {w | ∃ t ∈ g.treeSet, t.yield = w}

end Grammar

end Cslib.Language.TAG
