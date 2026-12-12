/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.UnaryInclusionDependencies

/-!
# Tests for unary inclusion dependencies

Three relations with two attributes each. The graph has the edges $0.0 \to 1.0$ and
$1.0 \to 2.1$. Transitivity gives $0[0] \subseteq 2[1]$, while no edge leaves $2.1$, so
$2[1] \subseteq 0[0]$ is not even finitely implied. Over a one-element domain the graph with no
edges already implies $0[0] \subseteq 0[1]$, so two distinct values are needed.
-/

namespace Cslib.Databases.UnaryInclusionDependenciesTests

private def schema : RelationalSchema where
  Name := Fin 3
  Attr _ := Fin 2
  finite_attr _ := inferInstance

private abbrev n₀ : AttrRef schema := ⟨(0 : Fin 3), (0 : Fin 2)⟩
private abbrev n₁ : AttrRef schema := ⟨(1 : Fin 3), (0 : Fin 2)⟩
private abbrev n₂ : AttrRef schema := ⟨(2 : Fin 3), (1 : Fin 2)⟩
private abbrev n₀' : AttrRef schema := ⟨(0 : Fin 3), (1 : Fin 2)⟩

private def edges : Set (AttrRef schema × AttrRef schema) := {(n₀, n₁), (n₁, n₂)}

private theorem edge₁ : (n₀, n₁) ∈ edges := Set.mem_insert _ _

private theorem edge₂ : (n₁, n₂) ∈ edges := Set.mem_insert_of_mem _ rfl

/-- The relation of an attribute. -/
private def rel (X : AttrRef schema) : Fin 3 := X.1

-- Transitivity: from 0[0] ⊆ 1[0] and 1[0] ⊆ 2[1], the dependency 0[0] ⊆ 2[1] follows.
example : Dependency.Implies ℕ (AttrRef.uindDeps edges) (.inclusion (IND.unary n₀.2 n₂.2)) :=
  (AttrRef.uind_implies_iff_reflTransGen (by decide : (0 : ℕ) ≠ 1)).mpr
    (Relation.ReflTransGen.tail (Relation.ReflTransGen.single edge₁) edge₂)

-- Only 2.1 is reachable from 2.1.
private theorem reach_n₂ {X : AttrRef schema}
    (h : Relation.ReflTransGen (fun X Y => (X, Y) ∈ edges) n₂ X) : X = n₂ := by
  induction h with
  | refl => rfl
  | tail _ hYZ ih =>
    subst ih
    rcases Set.mem_insert_iff.mp hYZ with h | h
    · have h' : rel n₂ = rel n₀ :=
        congrArg (fun p : AttrRef schema × AttrRef schema => rel p.1) h
      exact ((by decide : (2 : Fin 3) ≠ 0) h').elim
    · have h₁ := Set.mem_singleton_iff.mp h
      have h' : rel n₂ = rel n₁ :=
        congrArg (fun p : AttrRef schema × AttrRef schema => rel p.1) h₁
      exact ((by decide : (2 : Fin 3) ≠ 1) h').elim

-- No edge leaves 2.1, so 2[1] ⊆ 0[0] is not implied, not even on finite instances.
example : ¬Dependency.FinitelyImplies ℕ (AttrRef.uindDeps edges)
    (.inclusion (IND.unary n₂.2 n₀.2)) := fun h =>
  (by decide : (0 : Fin 3) ≠ 2) (congrArg rel (reach_n₂
    ((AttrRef.uind_finitelyImplies_iff_reflTransGen (by decide : (0 : ℕ) ≠ 1)).mp h)))

-- Over a one-element domain, the graph with no edges implies 0[0] ⊆ 0[1].
example : Dependency.Implies Unit (AttrRef.uindDeps (∅ : Set (AttrRef schema × AttrRef schema)))
    (.inclusion (IND.unary n₀.2 n₀'.2)) := by
  intro I _
  change (IND.unary n₀.2 n₀'.2).HoldsIn I
  rw [IND.unary_holdsIn_iff]
  intro t ht
  exact ⟨t, ht, rfl⟩

end Cslib.Databases.UnaryInclusionDependenciesTests
