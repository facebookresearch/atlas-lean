/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Logic.ActionLogicComplete

/-!
# Tests for completeness of action logic

These examples invoke `MathlibExt.ActionLogic.complete` on ordered residual contexts in MALC,
star multiplication in ACT, and finite powers and star-continuity in ACTω.

Source: S. Kuznetsov, “Action Logic is Undecidable” (doi:10.1145/3445810). Page references are to
the [author's version](https://arxiv.org/abs/1912.11273v1).
-/

@[expose] public section

namespace MathlibExtTest.Logic.ActionLogicComplete

open MathlibExt.ActionLogic

private abbrev p {i : Bool} : Formula (Fin 2) i := .var 0
private abbrev q {i : Bool} : Formula (Fin 2) i := .var 1

example : Derives .malc [p, p.under q] q := by
  apply complete
  intro B _ _ _ _ k _ ρ
  simpa [contextValue, Formula.eval] using
    (Residuation.under_iff (ρ 0) (Residuation.under (ρ 0) (ρ 1)) (ρ 1)).2 le_rfl

example : Derives .malc [q.over p, p] q := by
  apply complete
  intro B _ _ _ _ k _ ρ
  simpa [contextValue, Formula.eval] using
    (Residuation.over_iff (Residuation.over (ρ 1) (ρ 0)) (ρ 0) (ρ 1)).2 le_rfl

example : Derives .act [p, p.star] p.star := by
  apply complete
  intro B _ _ _ _ k hk ρ
  simpa [contextValue, Formula.eval] using (hk (ρ 0)).1.2

example : Derives .omega [p, p] p.star := by
  apply complete
  intro B _ _ _ _ k hk ρ
  simpa [contextValue, Formula.eval, pow_two] using (hk.2 (ρ 0)).1 ⟨2, rfl⟩

example (a : Formula (Fin 2) true)
    (h : ∀ n : ℕ, Valid.{0, 0} .omega (List.replicate n p) a) :
    Derives .omega [p.star] a := by
  apply complete
  intro B _ _ _ _ k hk ρ
  simp only [contextValue, List.map_singleton, List.prod_singleton, Formula.eval]
  apply (hk.2 (ρ 0)).2
  rintro _ ⟨n, rfl⟩
  simpa [contextValue, Formula.eval] using h n B k hk ρ

end MathlibExtTest.Logic.ActionLogicComplete
