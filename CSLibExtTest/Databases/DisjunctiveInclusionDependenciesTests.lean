/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.DisjunctiveInclusionDependencies

/-!
# Tests for disjunctive inclusion dependencies

Two binary relations `S` (`false`) and `K` (`true`), with natural-number values and variables.

* `swapDID` is `S(x, y) → K(x, y) ∨ K(y, x)`: a reversed row satisfies its second disjunct, and a
  row agreeing with the body row in the first column only satisfies neither disjunct.
* `existsDID` is `S(x, y) → ∃ z, K(x, z)`: the existential column is unconstrained, and the
  dependency is an inclusion dependency from `S` to `K`.
* `ofIND` turns `S[0] ⊆ K[1]` into a dependency with one disjunct.
* Over the empty set of values, a nullary body fact with no head fact violates a dependency
  although no assignment of values exists, so the assignment form needs nonempty values.
-/

namespace Cslib.Databases.DisjunctiveInclusionDependenciesTests

open DisjunctiveIND

private def schema : RelationalSchema where
  Name := Bool
  Attr _ := Fin 2

-- The variables `x = 0` at the first attribute and `y = 1` at the second.
private def xy : Fin 2 ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

-- The variables `y = 1` at the first attribute and `x = 0` at the second.
private def yx : Fin 2 ↪ ℕ :=
  ⟨fun i => 1 - i.val, fun a b h => Fin.ext (by have := a.isLt; have := b.isLt; simp at h; omega)⟩

-- The variables `x = 0` at the first attribute and `z = 2` at the second.
private def xz : Fin 2 ↪ ℕ :=
  ⟨fun i => 2 * i.val, fun a b h => Fin.ext (by simp at h; omega)⟩

-- `S(x, y) → K(x, y) ∨ K(y, x)`.
private def swapDID : DisjunctiveIND schema ℕ where
  m := 2
  one_le_m := by omega
  body := false
  bodyVars := xy
  head _ := true
  headVars := ![xy, yx]

-- `S(x, y) → ∃ z, K(x, z)`.
private def existsDID : DisjunctiveIND schema ℕ where
  m := 1
  one_le_m := le_rfl
  body := false
  bodyVars := xy
  head _ := true
  headVars _ := xz

private def reversed : schema.Instance ℕ
  | false => {![1, 2]}
  | true => {![2, 1]}

private def firstOnly : schema.Instance ℕ
  | false => {![1, 2]}
  | true => {![1, 3]}

-- The row (1, 2) of `S` is matched by the row (2, 1) of `K` through the second disjunct.
private theorem swapDID_holdsIn_reversed : swapDID.HoldsIn reversed := by
  rintro t (rfl : t = ![1, 2])
  exact ⟨(1 : Fin 2), ![2, 1], rfl,
    show ∀ p q : Fin 2, yx p = xy q → ![2, 1] p = ![1, 2] q by decide⟩

-- The row (1, 3) of `K` agrees with (1, 2) in the first column only: neither disjunct matches.
example : ¬ swapDID.HoldsIn firstOnly := by
  intro h
  obtain ⟨⟨_ | _ | n, hn⟩, s, (rfl : s = ![1, 3]), hmatch⟩ := h ![1, 2] rfl
  · exact absurd (hmatch (1 : Fin 2) (1 : Fin 2) rfl) (by decide)
  · exact absurd (hmatch (0 : Fin 2) (1 : Fin 2) rfl) (by decide)
  · exact absurd hn (by change ¬ n + 2 < 2; omega)

-- An empty extent of the body relation satisfies every dependency.
example (D : DisjunctiveIND schema ℕ) : D.HoldsIn (V := ℕ) fun _ => ∅ := fun _ h => h.elim

private def witness : schema.Instance ℕ
  | false => {![1, 2]}
  | true => {![1, 7]}

-- The existential variable `z` takes the value 7, which occurs nowhere in the body row.
private theorem existsDID_holdsIn_witness : existsDID.HoldsIn witness := by
  rintro t (rfl : t = ![1, 2])
  exact ⟨(0 : Fin 1), ![1, 7], rfl,
    show ∀ p q : Fin 2, xz p = xy q → ![1, 7] p = ![1, 2] q by decide⟩

-- The same through assignments: `μ` keeps `ν` on `x` and `y` and sends `z` to 7.
example : existsDID.HoldsIn witness := by
  rw [holdsIn_iff_forall_assignment]
  intro ν hν
  have h0 : ν 0 = 1 := congrFun (hν : ν ∘ xy = ![1, 2]) (0 : Fin 2)
  refine ⟨(0 : Fin 1), Function.update ν 2 7, fun q => ?_, ?_⟩
  · exact Function.update_of_ne (Nat.ne_of_lt (q : Fin 2).isLt) _ _
  · change (fun i : Fin 2 => Function.update ν 2 7 (2 * i.val)) = ![1, 7]
    funext i
    rcases i with ⟨_ | _ | n, hn⟩
    · simpa using h0
    · simp
    · omega

-- The one-disjunct dependency `existsDID` is an inclusion dependency from `S` to `K`.
example : ∃ d : IND schema, d.source = false ∧ d.target = true ∧ d.HoldsIn witness := by
  obtain ⟨d, hs, ht, h⟩ := existsDID.exists_ind_holdsIn_iff rfl
  exact ⟨d, hs, ht (0 : Fin 1), (h ℕ witness).1 existsDID_holdsIn_witness⟩

-- `S[0] ⊆ K[1]`.
private def col0 : Fin 1 ↪ schema.Attr false :=
  ⟨fun _ => (0 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩
private def col1 : Fin 1 ↪ schema.Attr true :=
  ⟨fun _ => (1 : Fin 2), fun _ _ _ => Subsingleton.elim _ _⟩
private def ind01 : IND schema := ⟨false, true, 1, col0, col1⟩

example : (ofIND ind01).m = 1 := rfl

-- The value 1 in the first column of `S` reappears in the second column of `K`.
example : (ofIND ind01).HoldsIn reversed := by
  rw [holdsIn_ofIND, ind01.holdsIn_iff_exists_row]
  rintro t (rfl : t = ![1, 2])
  exact ⟨![2, 1], rfl, fun _ => rfl⟩

-- In `firstOnly`, the second column of `K` holds only 3.
example : ¬ (ofIND ind01).HoldsIn firstOnly := by
  rw [holdsIn_ofIND, ind01.holdsIn_iff_exists_row]
  intro h
  obtain ⟨s, (rfl : s = ![1, 3]), he⟩ := h ![1, 2] rfl
  exact absurd (he (0 : Fin 1)) (by decide)

-- A nullary relation `A` (`false`) and a unary relation `B` (`true`).
private def nullarySchema : RelationalSchema where
  Name := Bool
  Attr b := Fin b.toNat
  finite_attr _ := inferInstance

-- `A() → ∃ y, B(y)`, with the single variable `y`.
private def nullaryDID : DisjunctiveIND nullarySchema Unit where
  m := 1
  one_le_m := le_rfl
  body := false
  bodyVars := ⟨fun i => i.elim0, fun i => i.elim0⟩
  head _ := true
  headVars _ := ⟨fun _ => (), fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩

-- Over the empty set of values: the fact `A()` and no fact of `B`.
private def emptyValues : nullarySchema.Instance Empty
  | false => Set.univ
  | true => ∅

-- The fact `A()` has no matching fact of `B`, so the dependency fails ...
example : ¬ nullaryDID.HoldsIn emptyValues := by
  intro h
  obtain ⟨_, _, hs, _⟩ := h (fun i => i.elim0) (Set.mem_univ _)
  exact hs

-- ... while the assignment form holds, as there is no assignment of a value to `y`.
example : ∀ ν : Unit → Empty, ν ∘ nullaryDID.bodyVars ∈ emptyValues nullaryDID.body →
    ∃ j, ∃ μ : Unit → Empty, (∀ q, μ (nullaryDID.bodyVars q) = ν (nullaryDID.bodyVars q)) ∧
      μ ∘ nullaryDID.headVars j ∈ emptyValues (nullaryDID.head j) :=
  fun ν => (ν ()).elim

end Cslib.Databases.DisjunctiveInclusionDependenciesTests
