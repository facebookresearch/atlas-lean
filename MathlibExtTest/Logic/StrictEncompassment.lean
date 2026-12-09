/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.StrictEncompassment
import Mathlib.Data.Fin.VecNotation

/-!
# Strict encompassment tests

Concrete strict-encompassment facts over a test language with two function symbols at each arity
(`MathlibExtTest.Logic.StrictEncompassment.TestLang`), exercising transitivity,
irreflexivity and well-foundedness of
`MathlibExt.Logic.StrictEncompassmentWanted.strictEncompasses_transitive_irreflexive_wellFounded`
on non-degenerate terms.
-/

@[expose] public section

namespace MathlibExtTest.Logic.StrictEncompassment

open MathlibExt.Logic.StrictEncompassmentWanted

/-- Test language with two function symbols at every arity. -/
abbrev TestLang : FirstOrder.Language where
  Functions := fun _ => Bool
  Relations := fun _ => Empty

/-- Binary application of the `true` symbol to the variables `0` and `1`. -/
def t : TestLang.Term ℕ :=
  FirstOrder.Language.Term.func (true : TestLang.Functions 2)
    (fun (i : Fin 2) => FirstOrder.Language.Term.var i.val)

/-- Binary application of the `false` symbol to `t` and the variable `2`. -/
def s : TestLang.Term ℕ :=
  FirstOrder.Language.Term.func (false : TestLang.Functions 2)
    ![t, FirstOrder.Language.Term.var 2]

/-- The variable `0`. -/
def u : TestLang.Term ℕ := FirstOrder.Language.Term.var 0

/-- `t` strictly encompasses `u`: `u` under the constant-`u` substitution is
the first argument of `t`, while no instance of `t` is the variable `u` since
every instance of `t` is a function application. -/
theorem strict_t_u : StrictEncompasses t u := by
  refine ⟨⟨fun _ => FirstOrder.Language.Term.var 0, Or.inr ⟨0, ?_⟩⟩, ?_⟩
  · simp [u, FirstOrder.Language.Term.subst, IsSubterm]
  · rintro ⟨σ, hσ⟩
    simp [u, t, FirstOrder.Language.Term.subst, IsSubterm] at hσ

/-- `s` strictly encompasses `t`: `t` under the mod-2 substitution is `t`
itself, occurring as the first argument of `s`, while no instance of `s`
occurs in `t`, since the root symbols differ and every proper subterm of `t`
is a variable. -/
theorem strict_s_t : StrictEncompasses s t := by
  refine ⟨⟨fun x => FirstOrder.Language.Term.var (x % 2), ?_⟩, ?_⟩
  · simp only [s, IsSubterm]
    refine Or.inr ⟨0, Or.inl ?_⟩
    have hsub : t.subst (fun x => FirstOrder.Language.Term.var (x % 2)) = t := by
      simp only [t, FirstOrder.Language.Term.subst]
      congr 1
      funext i
      congr 1
      have hlt := i.isLt
      omega
    rw [hsub]
    simp [t]
  · rintro ⟨σ, hσ⟩
    simp only [t, IsSubterm] at hσ
    rcases hσ with hroot | ⟨i, hi⟩
    · simp [s, t, FirstOrder.Language.Term.subst] at hroot
    · simp [s, t, FirstOrder.Language.Term.subst] at hi

/-- Transitivity composes the strict steps `s ▷ t` and `t ▷ u`. -/
example : StrictEncompasses s u :=
  (strictEncompasses_transitive_irreflexive_wellFounded TestLang ℕ).1 s t u
    strict_s_t strict_t_u

/-- Irreflexivity: the non-degenerate term `s` does not strictly encompass
itself. -/
example : ¬ StrictEncompasses s s :=
  (strictEncompasses_transitive_irreflexive_wellFounded TestLang ℕ).2.1 s

/-- Well-foundedness: `s` is accessible, so no infinite strict chain starts
at `s`. -/
example : Acc (Function.swap (@StrictEncompasses TestLang ℕ)) s :=
  (strictEncompasses_transitive_irreflexive_wellFounded TestLang ℕ).2.2.apply s

end MathlibExtTest.Logic.StrictEncompassment
