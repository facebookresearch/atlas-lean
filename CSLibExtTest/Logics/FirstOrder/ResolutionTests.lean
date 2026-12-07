/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.Resolution

/-! # Regression tests for the first-order resolution rule contracts -/

namespace Cslib.FirstOrderResolution

open FirstOrder

private def testLanguage : Language where
  Functions _ := Empty
  Relations _ := Empty

private def atomAt (x : ℕ) : Atom testLanguage := .equal (.var x) (.var x)

private theorem mgu_self (a : Atom testLanguage) : a.IsMGU a (fun x => .var x) :=
  ⟨rfl, fun τ _ => ⟨τ, fun _ => rfl⟩⟩

-- Distinct pivot variables are not enough if the premise tails overlap.
example : ¬ Apart [(true, atomAt 2)] [(false, atomAt 2)] (atomAt 0) (atomAt 1) := by
  intro h
  have hleft : 2 ∈ clauseVars [(true, atomAt 0), (true, atomAt 2)] := by
    simp [clauseVars, atomAt, Atom.vars, Language.Term.varFinset]
  have hright : 2 ∈ clauseVars [(false, atomAt 1), (false, atomAt 2)] := by
    simp [clauseVars, atomAt, Atom.vars, Language.Term.varFinset]
  exact (Finset.disjoint_left.mp h) hleft hright

-- Factoring two of three positive copies leaves two copies, not one.
example : FactorStep [(true, atomAt 0), (true, atomAt 0), (true, atomAt 0)]
    [(true, atomAt 0), (true, atomAt 0)] := by
  have h : FactorStep [(true, atomAt 0), (true, atomAt 0), (true, atomAt 0)]
      (substClause (fun x => .var x) [(true, atomAt 0), (true, atomAt 0)]) :=
    FactorStep.intro (C := [(true, atomAt 0)]) (List.Perm.refl _) (mgu_self (atomAt 0))
  exact h

-- A clause with just one positive and one negative occurrence cannot be factored.
example (Q : Clause testLanguage) :
    ¬ FactorStep [(true, atomAt 0), (false, atomAt 0)] Q := by
  intro h
  cases h with
  | @intro C a b sign σ hperm _ =>
    have hlength := hperm.length_eq
    have hnil : C = [] := List.length_eq_zero_iff.mp (by simpa using hlength.symm)
    subst C
    have signs := hperm.map Prod.fst
    cases sign
    · have hmem := signs.mem_iff.mp (by simp : true ∈ [(true, atomAt 0), (false, atomAt 0)].map Prod.fst)
      simp at hmem
    · have hmem := signs.mem_iff.mp (by simp : false ∈ [(true, atomAt 0), (false, atomAt 0)].map Prod.fst)
      simp at hmem

end Cslib.FirstOrderResolution
