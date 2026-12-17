/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Logic.KnuthBendixOrdering
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! # Tests for the Knuth–Bendix ordering

A signature with a constant `c`, a unary symbol `f` and a binary symbol `g`, two variables, the
precedence `f ≻ g ≻ c` and the admissible weights `w(c) = 1`, `w(f) = w(g) = 0` and `1` for each
variable. The examples exercise each case of the definition, the variable condition and
irreflexivity, and the general relation for weights and a precedence that `knuthBendixOrdering`
does not take. -/

open FirstOrder FirstOrder.Language MathlibExt.Logic.KnuthBendixOrderingWanted
open scoped NNReal

namespace KnuthBendixOrderingTest

/-- The function symbols of the test signature, by arity. -/
inductive Sym : ℕ → Type
  | c : Sym 0
  | f : Sym 1
  | g : Sym 2

/-- The test signature: the symbols `Sym` and no relation symbols. -/
abbrev sig : Language := ⟨Sym, fun _ => Empty⟩

/-- The two variables. -/
inductive Var
  | x
  | y

/-- The rank of a symbol in the precedence: `c` lowest, then `g`, then `f`. -/
def rank : FunctionSymbol sig → Fin 3
  | ⟨_, .c⟩ => 0
  | ⟨_, .g⟩ => 1
  | ⟨_, .f⟩ => 2

theorem rank_injective : Function.Injective rank := by
  rintro ⟨_, a⟩ ⟨_, b⟩ h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

instance instPartialOrderFunctionSymbolSig : PartialOrder (FunctionSymbol sig) :=
  PartialOrder.lift rank rank_injective

instance instFiniteFunctionSymbolSig : Finite (FunctionSymbol sig) :=
  Finite.of_injective rank rank_injective

/-- The weights: `1` for `c` and for each variable, `0` for `f` and `g`. -/
noncomputable def wt : FunctionSymbol sig ⊕ Var → ℝ≥0
  | .inl ⟨_, .c⟩ => 1
  | .inl ⟨_, .f⟩ => 0
  | .inl ⟨_, .g⟩ => 0
  | .inr _ => 1

/-- The term `f(t)`. -/
abbrev F (t : sig.Term Var) : sig.Term Var := Functions.apply₁ (L := sig) Sym.f t

/-- The term `g(t, u)`. -/
abbrev G (t u : sig.Term Var) : sig.Term Var := Functions.apply₂ (L := sig) Sym.g t u

/-- The constant `c` as a term. -/
abbrev C : sig.Term Var := Constants.term (L := sig) Sym.c

/-- The variable `x` as a term. -/
abbrev vx : sig.Term Var := .var .x

/-- The variable `y` as a term. -/
abbrev vy : sig.Term Var := .var .y

-- The weights are admissible, for the variable weight `1`.
theorem wt_variables : ∀ v : Var, wt (.inr v) = 1 := fun _ => rfl

theorem wt_constants : ∀ k : sig.Functions 0, 1 ≤ wt (.inl ⟨0, k⟩) := by
  intro k
  cases k
  simp [wt]

theorem wt_unary : ∀ u : sig.Functions 1, wt (.inl ⟨1, u⟩) = 0 →
    ∀ a : FunctionSymbol sig, a ≠ ⟨1, u⟩ → (⟨1, u⟩ : FunctionSymbol sig) > a := by
  intro u _ a ha
  cases u
  obtain ⟨_, a⟩ := a
  cases a
  · exact (by decide : (0 : Fin 3) < 2)
  · exact absurd rfl ha
  · exact (by decide : (1 : Fin 3) < 2)

/-- The Knuth–Bendix ordering of the test signature, with its characterization. -/
noncomputable abbrev kbo :=
  knuthBendixOrdering sig Var wt 1 one_pos wt_variables wt_constants wt_unary

-- Case (a): `f(x) ≻ x`: equal weights, and `f(x)` is `f` applied once to `x`.
theorem kbo_f_x : kbo.1 (F vx) vx := by
  refine (kbo.2 _ _).2 ⟨fun v => ?_, Or.inr ⟨?_, Or.inl ⟨.x, Sym.f, 1, le_rfl, rfl, rfl⟩⟩⟩
  · cases v <;> simp [occurrenceCount, Functions.apply₁]
  · simp [termWeight, Functions.apply₁, wt]

-- Case (a) with `n = 2`: `f(f(x)) ≻ x`.
example : kbo.1 (F (F vx)) vx := by
  refine (kbo.2 _ _).2 ⟨fun v => ?_, Or.inr ⟨?_, Or.inl ⟨.x, Sym.f, 2, by norm_num, rfl, rfl⟩⟩⟩
  · cases v <;> simp [occurrenceCount, Functions.apply₁]
  · simp [termWeight, Functions.apply₁, wt]

-- Case (1): `g(x, c) ≻ x`, of weight `2` against `1`.
example : kbo.1 (G vx C) vx := by
  refine (kbo.2 _ _).2 ⟨fun v => ?_, Or.inl ?_⟩
  · cases v <;> simp [occurrenceCount, Functions.apply₂, Constants.term, Fin.sum_univ_two]
  · norm_num [termWeight, Functions.apply₂, Constants.term, Fin.sum_univ_two, wt]

-- The variable condition: `g(c, c)` is heavier than `x` but contains no `x`, so `g(c, c) ⊁ x`.
example : ¬ kbo.1 (G C C) vx := by
  rw [kbo.2]
  rintro ⟨h, -⟩
  have h' := h .x
  simp [occurrenceCount, Functions.apply₂, Constants.term, Fin.sum_univ_two] at h'

-- Case (b): `f(g(x, y)) ≻ g(f(x), y)`, of equal weights, as `f ≻ g`.
example : kbo.1 (F (G vx vy)) (G (F vx) vy) := by
  refine (kbo.2 _ _).2 ⟨fun v => ?_, Or.inr ⟨?_, Or.inr (Or.inl
    ⟨1, 2, Sym.f, Sym.g, _, _, rfl, rfl, (by decide : (1 : Fin 3) < 2)⟩)⟩⟩
  · cases v <;> simp [occurrenceCount, Functions.apply₁, Functions.apply₂, Fin.sum_univ_two]
  · simp [termWeight, Functions.apply₁, Functions.apply₂, Fin.sum_univ_two, wt]

-- Case (c): `g(f(x), y) ≻ g(x, y)`, as `f(x) ≻ x` in the first argument.
example : kbo.1 (G (F vx) vy) (G vx vy) := by
  refine (kbo.2 _ _).2 ⟨fun v => ?_, Or.inr ⟨?_, Or.inr (Or.inr
    ⟨2, Sym.g, _, _, rfl, rfl, 0, fun j hj => absurd hj (Fin.not_lt_zero j), kbo_f_x⟩)⟩⟩
  · cases v <;> simp [occurrenceCount, Functions.apply₁, Functions.apply₂, Fin.sum_univ_two]
  · simp [termWeight, Functions.apply₁, Functions.apply₂, Fin.sum_univ_two, wt]

-- Irreflexivity on a variable: `x ⊁ x`; no positive iterate of `f` is a variable.
example : ¬ kbo.1 vx vx := by
  rw [kbo.2]
  rintro ⟨-, h | ⟨-, ⟨_, _, n, hn, -, h⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩⟩
  · exact lt_irrefl _ h
  · obtain _ | k := n
    · exact absurd hn (by norm_num)
    · rw [Function.iterate_succ_apply'] at h
      cases h
  · cases h
  · cases h

-- Irreflexivity on a constant: `c ⊁ c`; the precedence is irreflexive and `c` has no arguments.
example : ¬ kbo.1 C C := by
  rw [kbo.2]
  rintro ⟨-, h | ⟨-, ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, h₁, h₂, h⟩ | ⟨_, _, _, _, h₁, h₂, h⟩⟩⟩
  · exact lt_irrefl _ h
  · cases h
  · cases h₁
    cases h₂
    exact lt_irrefl _ h
  · cases h₁
    cases h₂
    obtain ⟨i, -⟩ := h
    exact i.elim0

-- The general relation for weights that `knuthBendixOrdering` does not take: every weight `0`,
-- the variables' included.
example : KnuthBendixRel (L := sig) (X := Var) (fun _ => 0) (F (G vx vy)) (G vx vy) := by
  rw [knuthBendixRel_iff (L := sig)]
  refine ⟨fun v => ?_, Or.inr ⟨?_, Or.inr (Or.inl
    ⟨1, 2, Sym.f, Sym.g, _, _, rfl, rfl, (by decide : (1 : Fin 3) < 2)⟩)⟩⟩
  · cases v <;> simp [occurrenceCount, Functions.apply₁, Functions.apply₂, Fin.sum_univ_two]
  · simp [termWeight, Functions.apply₁, Functions.apply₂, Fin.sum_univ_two]

-- The general relation for a precedence that is not a strict order, every symbol above every
-- symbol: `g(x, y) ≻ f(g(x, y))` by case (b), at equal weights.
example : @KnuthBendixRel sig Var ⟨fun _ _ => True⟩ wt (G vx vy) (F (G vx vy)) := by
  refine (@knuthBendixRel_iff sig Var ⟨fun _ _ => True⟩ _ _ _).2 ⟨fun v => ?_, Or.inr ⟨?_,
    Or.inr (Or.inl ⟨2, 1, Sym.g, Sym.f, _, _, rfl, rfl, trivial⟩)⟩⟩
  · cases v <;> simp [occurrenceCount, Functions.apply₁, Functions.apply₂, Fin.sum_univ_two]
  · simp [termWeight, Functions.apply₁, Functions.apply₂, Fin.sum_univ_two, wt]

end KnuthBendixOrderingTest
