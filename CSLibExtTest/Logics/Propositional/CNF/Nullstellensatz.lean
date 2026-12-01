/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.CNF.Nullstellensatz

open MvPolynomial
open Cslib.Logic.Nullstellensatz Cslib.Logic.LegacyPL

namespace Cslib.Logic.NullstellensatzTest

private noncomputable def opposed (j : Fin 2) : MvPolynomial (Fin 1) ℚ :=
  if j = 0 then X 0 else 1 - X 0

private noncomputable def opposedCertificate : Refutation opposed where
  equationMultiplier _ := 1
  booleanMultiplier _ := 0
  identity := by
    have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hu]
    simp [opposed]

noncomputable example : MultilinearRefutation opposed := opposedCertificate.toMultilinear

example : opposedCertificate.toMultilinear.degree ≤ opposedCertificate.degree :=
  opposedCertificate.toMultilinear_degree_le

example : opposedCertificate.toMultilinear.size ≤ opposedCertificate.size :=
  opposedCertificate.toMultilinear_size_le

example : ¬ Nonempty (Refutation (fun j : Fin 0 => (Fin.elim0 j : MvPolynomial (Fin 1) ℚ))) := by
  rintro ⟨r⟩
  exact r.sound (fun _ => false) (fun j => Fin.elim0 j)

example : Nonempty (Refutation (fun _ : Fin 1 =>
    X (0 : Fin 1) ^ 2 - X 0 - (1 : MvPolynomial (Fin 1) ℚ))) := by
  apply exists_refutation
  rintro ⟨ρ, h⟩
  have e := h 0
  cases b : ρ 0 <;> simp [bit, b] at e

example (ρ : Fin 1 → Bool) :
    eval (fun i => bit ℚ (ρ i))
      (CNFClause.nullstellensatzPolynomial ℚ (fun _ => (0 : Fin 1)) [(3, true), (8, false)])
      = 0 := by
  rw [CNFClause.eval_nullstellensatzPolynomial_eq_zero_iff]
  cases ρ 0 <;> simp

example : squarefreeExponent (Finsupp.single (0 : Fin 1) 4) 0 = 1 := by
  simp [squarefreeExponent]

-- Identifying the variables 3 and 8 gives contradictory equations, but the original
-- CNF is satisfiable. This example tests the relabeling caveat, not CNF unsatisfiability.
example : CNFSat [[(3, true)], [(8, false)]] := by
  rw [cnfSat_iff_exists_satisfies]
  exact ⟨fun n => n == 3, by simp⟩

example : Nonempty (Refutation
    (CNF.nullstellensatzEquations ℚ (fun _ => (0 : Fin 1)) [[(3, true)], [(8, false)]])) := by
  rw [CNF.nonempty_nullstellensatzRefutation_iff]
  rintro ⟨ρ, h⟩
  have htrue := h [(3, true)] (by simp)
  have hfalse := h [(8, false)] (by simp)
  simp [Function.comp_def] at htrue hfalse
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

private def contradictory : CNF := [[(3, true)], [(3, false)], [(8, true)]]

-- The label function is not globally injective, but distinguishes 3 and 8.
private def sparseLabel (n : ℕ) : Fin 2 := if n = 8 then 1 else 0

private theorem sparseLabel_injOn : Set.InjOn sparseLabel (↑contradictory.vars : Set ℕ) := by
  have hv : contradictory.vars = {3, 8} := by decide
  intro x hx y hy heq
  change x ∈ contradictory.vars at hx
  change y ∈ contradictory.vars at hy
  simp only [hv, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [sparseLabel]

example : Nonempty (Refutation (contradictory.nullstellensatzEquations ℚ sparseLabel)) := by
  rw [CNF.nonempty_nullstellensatzRefutation_iff_not_cnfSat ℚ _ _ sparseLabel_injOn,
    cnfSat_iff_exists_satisfies]
  rintro ⟨ρ, h⟩
  have htrue := h [(3, true)] (by simp [contradictory])
  have hfalse := h [(3, false)] (by simp [contradictory])
  simp at htrue hfalse
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

end Cslib.Logic.NullstellensatzTest
