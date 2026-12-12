/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.AntitheticERCholesterol
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Dimension.Constructions
import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Two distinct positive steady states, and a boundary case for specialization of the ideal. -/

open AntitheticERCholesterol MvPolynomial

namespace AntitheticERCholesterolTest

-- Same rates and different positive LDL inputs. The four set points stay (2, 2, 3, 1),
-- while all nine other concentrations change.
example : massAction (fun _ ↦ 1) (fun _ ↦ 1) 2 1 1 1 (2 : ℝ)
    ![1, 2, 1, 1, 1/2, 1, 3, 2, 2, 1/2, 2, 1, 1] = 0 := by
  funext i
  fin_cases i <;> norm_num [massAction]

example : massAction (fun _ ↦ 1) (fun _ ↦ 1) 2 1 1 1 (3 : ℝ)
    ![1/2, 4, 1/2, 1/2, 1/3, 1, 3, 2, 2, 1/4, 4, 1/2, 1/2] = 0 := by
  funext i
  fin_cases i <;> norm_num [massAction]

-- In the all-unit specialization, the eliminated ideal contains the input itself.
-- This is ideal membership, not just a claim about the absence of positive equilibria.
private abbrev ModelRing := MvPolynomial (Fin 14) ℝ

private noncomputable def unitRates : Fin 13 → ModelRing :=
  massAction (fun _ ↦ 1) (fun _ ↦ 1) 1 1 1 1 (X 13) (fun i ↦ X i.castSucc)

private theorem input_mem_unitIdeal : X 13 ∈ Ideal.span (Set.range unitRates) := by
  let I := Ideal.span (Set.range unitRates)
  have hf (i : Fin 13) : unitRates i ∈ I := Ideal.subset_span ⟨i, rfl⟩
  have hcert : (X 13 : ModelRing) =
      X 13 * (unitRates 0 + X 1 * (unitRates 2 + unitRates 4)) +
      X 1 * (1 + X 12) * (unitRates 5 + unitRates 6 + unitRates 7 + unitRates 8 +
        unitRates 10 + unitRates 1 - unitRates 0) := by
    have hc : (1 : Fin 13).castSucc = 1 := by decide
    have hp : (12 : Fin 13).castSucc = 12 := by decide
    simp only [unitRates, massAction, Matrix.cons_val, one_mul, hc, hp]
    ring
  rw [hcert]
  exact I.add_mem (I.mul_mem_left _ (I.add_mem (hf 0) (I.mul_mem_left _ (I.add_mem (hf 2) (hf 4)))))
    (I.mul_mem_left _ (I.sub_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (hf 5)
      (hf 6)) (hf 7)) (hf 8)) (hf 10)) (hf 1)) (hf 0)))

-- The small ring has coordinates (Ce, CL), embedded as (X 7, X 13) in the full ring.
-- At (Ce, CL) = (1, 1), every multiple of Ce - 1 is zero whereas CL evaluates to one.
example : Ideal.comap (rename (R := ℝ) (![7, 13] : Fin 2 → Fin 14)).toRingHom
      (Ideal.span (Set.range unitRates)) ≠ Ideal.span {X (0 : Fin 2) - 1} := by
  intro heq
  have h : X (1 : Fin 2) ∈ Ideal.comap (rename (R := ℝ) (![7, 13] : Fin 2 → Fin 14)).toRingHom
      (Ideal.span (Set.range unitRates)) := by
    change rename (![7, 13] : Fin 2 → Fin 14) (X 1 : MvPolynomial (Fin 2) ℝ) ∈
      Ideal.span (Set.range unitRates)
    rw [rename_X]
    exact input_mem_unitIdeal
  rw [heq] at h
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp h
  have := congrArg (eval (fun _ : Fin 2 ↦ (1 : ℝ))) hq
  simp at this

open MathlibExt.Biology.Dynamics.ComplexBalanced in
-- With fourteen species (including the input), a 23-complex, two-linkage-class network
-- cannot have deficiency six: that would require fifteen independent reaction vectors.
example {ρ : Type*} (N : ReactionNetwork (Fin 14) ρ) [Finite N.complexes]
    (hm : Nat.card N.complexes = 23) (hl : N.numLinkageClasses = 2) : 7 ≤ N.deficiency := by
  have hr := Submodule.finrank_le N.stoichiometricSubspace
  rw [Module.finrank_fin_fun] at hr
  unfold ReactionNetwork.deficiency
  rw [hm, hl]
  omega

end AntitheticERCholesterolTest
