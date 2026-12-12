/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueryAtomHomomorphisms

/-!
# Tests for homomorphisms between sets of atoms with constants

* An infinite target: `(S, (x))` with `S = {R(x, y)}` maps to the infinite set of atoms
  `R(n, n + 1)` with the tuple `(0)`.
* Constants are fixed: no homomorphism sends the atom `R(1)` to the atom `R(2)`.
* The query special case: `Q(x) :- R(x, y)` maps to `Q(x) :- R(x, 7)` through `y ↦ 7`, read as a
  homomorphism of atom sets.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueryAtomHomomorphismsTests

open Cslib.Databases.ConjunctiveQueries.WithConstants

/-- The infinite set of atoms `R(n, n + 1)`, `n ∈ ℕ`, with `R` the relation `0`. -/
def successorAtoms : Set (ℕ × List Term) :=
  {a | ∃ n : ℕ, a = (0, [.const n, .const (n + 1)])}

/-- `({R(x, y)}, (x)) → (successorAtoms, (0))`, through `x ↦ 0`, `y ↦ 1`. -/
example : HasAtomHom {(0, [.var 0, .var 1])} [.var 0] successorAtoms [.const 0] :=
  ⟨fun v => .const v, by
    refine ⟨fun a ha => ?_, rfl⟩
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact ⟨0, rfl⟩⟩

/-- Constants are fixed: no homomorphism sends `R(1)` to `R(2)`. -/
example : ¬ HasAtomHom {(0, [.const 1])} [] {(0, [.const 2])} [] := by
  rintro ⟨h, hS, -⟩
  have := hS _ rfl
  simp [Term.subst] at this

/-- `Q(x) :- R(x, y)`. -/
def anyEdge : Query := ⟨[.var 0], [(0, [.var 0, .var 1])]⟩

/-- `Q(x) :- R(x, 7)`. -/
def withSeven : Query := ⟨[.var 0], [(0, [.var 0, .const 7])]⟩

/-- `(anyEdge, (x)) → (withSeven, (x))` as a homomorphism of atom sets, through `y ↦ 7`. -/
example : HasAtomHom (↑anyEdge.atoms) anyEdge.head (↑withSeven.atoms) withSeven.head := by
  refine (exists_hom_iff_hasAtomHom anyEdge withSeven).mp
    ⟨fun v => if v = 1 then .const 7 else .var v, ?_⟩
  simp [Hom, anyEdge, withSeven, Term.subst]

end Cslib.Databases.ConjunctiveQueryAtomHomomorphismsTests
