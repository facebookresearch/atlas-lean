/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.GenericActiveDomain

/-!
# Tests for generic database mappings

Statement pin. Relational algebra queries are generic for their constants (`Expr.eval_mapVal`),
so the theorem bounds their values. An infinite value type is needed: over `Unit` the constant
mapping onto the tuple with value `()` is generic, but `()` occurs neither among the constants nor
in the empty database.
-/

@[expose] public section

namespace Cslib.Databases.GenericActiveDomainTests

open Cslib.Databases

-- Statement pin.
example {N A D : Type*} [Infinite D] [Fintype N] [Fintype A] [DecidableEq D] {C : Finset D}
    {q : (N → Finset (Tuple A D)) → Finset (Tuple A D)} (hq : IsGeneric C q)
    (db : N → Finset (Tuple A D)) : adom (q db) ⊆ C ∪ adomDB db :=
  adom_subset_of_isGeneric hq db

/-- Relational algebra queries are generic for their constants. -/
theorem isGeneric_eval (e : Expr (Fin 1) (Fin 3) ℕ) : IsGeneric e.consts fun db => e.eval db :=
  fun ρ hρ db => Expr.eval_mapVal ρ db e hρ

-- Hence every value of a query result is a constant of the query or a value of the database.
example (e : Expr (Fin 1) (Fin 3) ℕ) (db : Fin 1 → Finset (Tuple (Fin 3) ℕ)) :
    adom (e.eval db) ⊆ e.consts ∪ adomDB db :=
  adom_subset_of_isGeneric (isGeneric_eval e) db

/-- The constant mapping onto the single tuple with value `()`. -/
def constUnit : (Fin 1 → Finset (Tuple (Fin 1) Unit)) → Finset (Tuple (Fin 1) Unit) :=
  fun _ => {fun _ => some ()}

/-- Every permutation of `Unit` is the identity, so `constUnit` is `∅`-generic. -/
theorem isGeneric_constUnit : IsGeneric ∅ constUnit := by
  intro ρ _ _
  have hfix : ∀ t : Tuple (Fin 1) Unit, Tuple.mapVal ρ t = t := by
    intro t
    funext x
    change (t x).map ρ = t x
    cases t x <;> rfl
  change ({fun _ => some ()} : Finset (Tuple (Fin 1) Unit)) =
    ({fun _ => some ()} : Finset (Tuple (Fin 1) Unit)).image (Tuple.mapVal ρ)
  rw [Finset.image_singleton, hfix]

-- An infinite value type is needed: the bound fails for `constUnit` on the empty database.
example : ¬ adom (constUnit fun _ => ∅) ⊆
    ∅ ∪ adomDB (fun _ : Fin 1 => (∅ : Finset (Tuple (Fin 1) Unit))) := by
  intro h
  have h1 : () ∈ adom (constUnit fun _ => ∅) :=
    mem_adom.mpr ⟨_, Finset.mem_singleton_self _, 0, rfl⟩
  have h2 := h h1
  simp at h2

end Cslib.Databases.GenericActiveDomainTests
