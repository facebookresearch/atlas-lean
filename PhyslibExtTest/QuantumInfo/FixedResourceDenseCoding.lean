/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FixedResourceDenseCoding
import QuantumInfo.States.Entanglement
import Mathlib.Tactic.NormNum

noncomputable section

open Complex Matrix Finset FixedResourceDenseCoding
open scoped Matrix Kronecker MState

namespace FixedResourceDenseCodingExamples

/-- Computational labels for a qubit in cyclic coordinates. -/
private abbrev Q := ZMod 2

private lemma log2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'

private lemma uniform_bits : entropyBits (MState.uniform : MState Q) = 1 := by
  rw [entropyBits, Sᵥₙ_eq_trace_cfc_negMulLog]; unfold MState.uniform
  rw [MState.coe_ofClassical, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  change Hₛ (ProbDistribution.uniform (α := Q)) / Real.log 2 = 1
  rw [Hₛ_uniform, Finset.card_univ, ZMod.card]; norm_num

-- On a Bell state the uniform Weyl alphabet has two bits of Holevo information.
example : holevoBits (MState.pure (Ket.MES Q)) ProbDistribution.uniform weylUnitary = 2 := by
  have h := (optimal_holevo (MState.pure (Ket.MES Q))).2
  have e : entropyBits (MState.pure (Ket.MES Q)).traceLeft = 1 := by
    rw [entropyBits, Sᵥₙ_of_partial_eq, traceRight_pure_MES]
    exact uniform_bits
  rw [h, e]; norm_num [entropyBits, Real.logb, log2_ne]

-- A fully mixed pair yields no information when Alice may only apply a unitary to her share.
example : IsGreatest {s : ℝ | ∃ (X : Type) (fX : Fintype X), letI := fX
    ∃ (p : ProbDistribution X) (U : X → Matrix.unitaryGroup Q ℂ),
      holevoBits (MState.uniform : MState (Q × Q)) p U = s} 0 := by
  have h := (optimal_holevo (MState.uniform : MState (Q × Q))).1
  have eu : entropyBits (MState.uniform : MState (Q×Q)) = 2 := by
    rw [entropyBits, Sᵥₙ_eq_trace_cfc_negMulLog]; unfold MState.uniform
    rw [MState.coe_ofClassical, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
    change Hₛ (ProbDistribution.uniform (α := Q×Q)) / Real.log 2 = 2
    rw [Hₛ_uniform, Finset.card_univ, Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rw [Real.log_mul (by norm_num) (by norm_num)]; norm_num; field_simp [log2_ne]; ring
  have hm : (MState.uniform : MState (Q×Q)).traceLeft = MState.uniform := by
    ext i j
    simp [MState.uniform, MState.traceLeft, HermitianMat.traceLeft, Matrix.traceLeft,
      HermitianMat.diagonal, MState.ofClassical, Matrix.diagonal_apply,
      ProbDistribution.uniform_def, Fintype.card_prod, ZMod.card]
    split_ifs <;> norm_num
  rw [hm, eu, uniform_bits] at h
  norm_num [Real.logb, log2_ne] at h; exact h

/-- Shared classical bit: equal probability on the words 00 and 11, zero elsewhere. -/
private def correlated : MState (Q × Q) := MState.ofClassical <| ProbDistribution.mk'
  (fun x : Q × Q ↦ if x.1 = x.2 then (1/2 : ℝ) else 0)
  (by intro x; split <;> norm_num) (by simp [Fintype.sum_prod_type, ZMod.card])

-- This mixed resource has correlations but no dense-coding advantage: the best code gives one bit.
example : holevoBits correlated ProbDistribution.uniform weylUnitary = 1 := by
  have hB : correlated.traceLeft = MState.uniform := by
    ext i j; simp [correlated, MState.traceLeft, HermitianMat.traceLeft, Matrix.traceLeft,
      MState.uniform, MState.ofClassical, HermitianMat.diagonal, Matrix.diagonal_apply,
      ProbDistribution.mk', ProbDistribution.uniform_def, ZMod.card]
    split_ifs <;> simp_all [apply_ite]
  have hS : entropyBits correlated = 1 := by
    rw [entropyBits, Sᵥₙ_eq_trace_cfc_negMulLog]; unfold correlated
    rw [MState.coe_ofClassical, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
    change (∑ x : Q × Q, Real.negMulLog (if x.1 = x.2 then 1/2 else 0)) / Real.log 2 = 1
    simp [Fintype.sum_prod_type, apply_ite, Real.negMulLog, ZMod.card]
    field_simp [log2_ne]; norm_num
  rw [(optimal_holevo correlated).2, hB, uniform_bits, hS]; norm_num [Real.logb, log2_ne]

-- Phase before shift: on input |1⟩ the qutrit message (1,1) has a nonreal phase at |2⟩.
example : (weylUnitary ((1,1) : ZMod 3 × ZMod 3)).val 2 1 = ZMod.stdAddChar (1 : ZMod 3) ∧
    (weylUnitary ((1,1) : ZMod 3 × ZMod 3)).val 0 1 = 0 := by
  constructor <;> norm_num [weylUnitary]; decide

-- An asymmetric product input distinguishes the sent and retained registers. Bob's imaginary
-- coherence is preserved; the uniform sender contributes a factor of one half.
example : let b : Ket Q := ⟨![(3/5 : ℂ), (4/5 : ℂ)*I], by
            change ∑ i : Fin 2, ‖(![(3/5 : ℂ), (4/5 : ℂ)*I]) i‖^2 = 1
            norm_num [Fin.sum_univ_two]⟩
    let ρ := MState.pure (Ket.basis (1 : Q)) ⊗ᴹ MState.pure b
    (averageState ρ ProbDistribution.uniform weylUnitary).m (0,0) (0,1) = -(6/25 : ℂ)*I := by
  intro b ρ; rw [weyl_average]; simp only [ρ, MState.traceLeft_prod_eq]
  change (MState.uniform : MState Q).m 0 0 * (MState.pure b).m 0 1 = _
  rw [MState.pure_apply]; change _ * ((3/5 : ℂ) * (starRingEnd ℂ) ((4/5 : ℂ)*I)) = _
  have hc : (starRingEnd ℂ) ((4/5 : ℂ)*I) = (4/5 : ℂ)*(-I) := by
    rw [map_mul, map_div₀, map_ofNat, map_ofNat, Complex.conj_I]
  rw [hc]; norm_num [MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal,
    Complex.ext_iff]

-- A one-symbol code cannot transmit anything, even with an entangled shared resource.
example (ρ : MState (Q × Q)) : holevoBits ρ (ProbDistribution.constant ())
    (fun _ ↦ (1 : Matrix.unitaryGroup Q ℂ)) = 0 := by
  have hm : averageState ρ (ProbDistribution.constant ()) (fun _ ↦ 1) = encodedState ρ 1 := by
    ext1; apply HermitianMat.ext
    change (Ensemble.mix _).m = _; rw [Ensemble.mix_of]; simp [ProbDistribution.constant]
  rw [holevoBits, hm]; simp [ProbDistribution.constant]

end FixedResourceDenseCodingExamples
