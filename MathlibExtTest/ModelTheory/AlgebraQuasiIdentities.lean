/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.AlgebraQuasiIdentities

open FirstOrder FirstOrder.Language

private inductive UnarySymbol : ℕ → Type where
  | toggle : UnarySymbol 1

private abbrev unaryLanguage : Language := ⟨UnarySymbol, fun _ => Empty⟩

local instance : unaryLanguage.Structure (Bool × Bool) where
  funMap op x := by
    cases op
    exact (!(x 0).1, (x 0).2)
  RelMap r _ := Empty.elim r

local instance : unaryLanguage.Structure Bool where
  funMap op x := by cases op; exact x 0
  RelMap r _ := Empty.elim r

private def projectTag : (Bool × Bool) →[unaryLanguage] Bool where
  toFun := Prod.snd
  map_fun' op _ := by cases op; rfl
  map_rel' r _ := Empty.elim r

private def varX : unaryLanguage.Term Bool := .var false
private def varY : unaryLanguage.Term Bool := .var true
private def toggleX : unaryLanguage.Term Bool := .func UnarySymbol.toggle (fun _ => varX)

-- The premise has no solution in the source: the operation flips the first coordinate.
private theorem sourceValid :
    ModelsTermImplication (Bool × Bool) [(toggleX, varX)] varX varY := by
  intro x h
  have he : toggleX.realize x = varX.realize x := h (toggleX, varX) (List.mem_singleton_self _)
  rw [toggleX, Term.realize_func, varX] at he
  simp only [Term.realize_var] at he
  have hbit : Bool.not ((x false).1) = (x false).1 := congrArg Prod.fst he
  generalize (x false).1 = b at hbit
  cases b <;> contradiction

-- Every point is fixed in the target, but distinct Boolean values refute the conclusion.
private theorem targetInvalid : ¬ ModelsTermImplication Bool [(toggleX, varX)] varX varY := by
  intro h
  have hbad := h (fun b : Bool => b) (by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    change toggleX.realize (fun b => b) = varX.realize (fun b => b)
    rw [toggleX, Term.realize_func]
    rfl)
  have hb : false = true := by simpa only [varX, varY, Term.realize_var] using hbad
  exact Bool.noConfusion hb

-- A surjective homomorphism need not preserve an implication with a premise.
example : ∃ f : (Bool × Bool) →[unaryLanguage] Bool,
    Function.Surjective f ∧ ModelsTermImplication (Bool × Bool) [(toggleX, varX)] varX varY ∧
      ¬ ModelsTermImplication Bool [(toggleX, varX)] varX varY :=
  ⟨projectTag, fun b => ⟨(false, b), rfl⟩, sourceValid, targetInvalid⟩

example (S : unaryLanguage.Substructure (Bool × Bool)) :
    ModelsTermImplication (↥S) [(toggleX, varX)] varX varY :=
  ModelsTermImplication.of_substructure S sourceValid
