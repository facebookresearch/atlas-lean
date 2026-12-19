/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TrimmedNeighborLists
public import Mathlib.Data.Fintype.Option

/-!
# A sharp two-row example with parallel labels

The two rows have endpoint lists $(\infty,\infty,0)$ and $(\infty,\infty,1)$. Retaining
labels zero and one in each row leaves the singleton shared endpoint; both rows qualify there
at quota two, despite having just one *distinct* neighbor inside the target.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace TrimmedNeighborListsTest

open MathlibExt.Combinatorics.SimpleGraph.TrimmedNeighborLists Finset

/-- **Exact loss and partial agreement at a repeated endpoint.** On two Boolean rows with
three labels each, only label two is private to the row. Originally three vertices are
reached. At quota two on both rows the optimal union costs one, attaining $3-2(3-2)=1$;
at quotas two and three it costs two. A one-vertex budget then lists only one row at best.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §5.3, Proposition 5.33, pp. 154–155; the partial-quota examples
and sharp deletion count are diagnostics here, not examples from the proposition. -/
theorem parallel : let f := fun (x : Bool) (d : Fin 3) ↦ if d = 2 then some x else none
    let r := fun x : Bool ↦ if x then 3 else 2
    (reached f univ (fun _ ↦ univ)).card = 3 ∧
      (reached f univ (fun _ ↦ {0,1})).card = 1 ∧ (listed f (fun _ ↦ 2) {none}).card = 2 ∧
      profile f (fun _ ↦ 2) 2 = 1 ∧ worst f r 1 = 1 ∧ profile f r 2 = 2 := by
  intro f r
  have check (q : Bool → ℕ) (b : ℕ) (hb : 0 < b) (lo : worst f q (b-1) < 2)
      (hi : 2 ≤ worst f q b) : profile f q 2 = (b : WithTop ℕ) := by
    have hl := (inverse_profile f q 2 (b-1)).not.mp lo.not_ge
    have hu := (inverse_profile f q 2 b).mp hi
    lift profile f q 2 to ℕ using (lt_top_iff_ne_top.mp (hu.trans_lt (WithTop.coe_lt_top _))) with v
    have h₁ : ¬v ≤ b-1 := fun h ↦ hl (WithTop.coe_le_coe.mpr h)
    have h₂ : v ≤ b := WithTop.coe_le_coe.mp hu
    exact congrArg (fun z : ℕ ↦ (z : WithTop ℕ)) (show v = b by omega)
  refine ⟨?_, ?_, ?_, check _ 1 (by decide) ?_ ?_, ?_, check _ 2 (by decide) ?_ ?_⟩
  all_goals dsimp only [f, r]; decide +kernel

-- No legal masks if more rows are requested than exist, even when all quotas are zero.
example : profile (fun (_ : Bool) (_ : Unit) ↦ false) (fun _ ↦ 0) 3 = ⊤ := by
  simpa using attainment (fun (_ : Bool) (_ : Unit) ↦ false) (fun _ ↦ 0) 3

-- At `K = 0` both sides of `full` are false (here with `b = 0`): the empty target meets no row,
-- and the empty row set has no neighbor. The source's strict threshold is vacuous there.
example : ¬ ∀ T : Finset Bool, T.card ≤ 0 →
    (listed (fun (_ : Bool) (_ : Unit) ↦ false) (fun _ ↦ Fintype.card Unit) T).card < 0 :=
  fun h ↦ Nat.not_lt_zero _ (h ∅ (by simp))

example : ¬ ∀ S : Finset Bool, S.card = 0 →
    0 < (reached (fun (_ : Bool) (_ : Unit) ↦ false) S (fun _ ↦ univ)).card := by
  intro h; simpa [reached] using h ∅ rfl

end TrimmedNeighborListsTest
