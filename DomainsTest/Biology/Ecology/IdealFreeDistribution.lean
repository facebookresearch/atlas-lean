/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IdealFreeDistribution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Checks for the ideal free distribution -/

open Domains.Biology.Ecology.IdealFreeDistribution
open MathlibExt.Biology.Dynamics.AsymmetricESS (IsMixed)

-- Two patches with payoffs `V₀(x) = 2 - x` and `V₁(x) = 2 - 2x`, both strictly decreasing.
private noncomputable def ifdPayoff : Fin 2 → ℝ → ℝ :=
  ![fun x => 2 - x, fun x => 2 - 2 * x]

private lemma ifdPayoff_strictAntiOn (i : Fin 2) : StrictAntiOn (ifdPayoff i) (Set.Ici 0) := by
  intro a _ b _ hab
  fin_cases i <;> simp [ifdPayoff] <;> linarith

-- The distributions used below.
private noncomputable def ifdStar : Fin 2 → ℝ := ![2 / 3, 1 / 3]

private noncomputable def ifdHalf : Fin 2 → ℝ := ![1 / 2, 1 / 2]

private lemma ifdHalf_isMixed : IsMixed ifdHalf :=
  ⟨fun i => by fin_cases i <;> norm_num [ifdHalf], by norm_num [ifdHalf, Fin.sum_univ_two]⟩

private lemma ifdHalf_ne_ifdStar : ifdHalf ≠ ifdStar := fun h => by
  have h0 := congr_fun h 0
  norm_num [ifdHalf, ifdStar] at h0

-- At total density `M = 1`, `(2/3, 1/3)` is an IFD: both patches are occupied and pay `4/3`.
private lemma ifdStar_isIFD : IsIFD 1 ifdPayoff ifdStar := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num [ifdStar], by
    norm_num [ifdStar, Fin.sum_univ_two]⟩, 4 / 3, fun i => ?_⟩
  fin_cases i <;> norm_num [ifdPayoff, ifdStar]

-- `(1/2, 1/2)` is no IFD at `M = 1`: both patches are occupied, but they pay `3/2` and `1`.
private lemma not_ifdHalf_isIFD : ¬ IsIFD 1 ifdPayoff ifdHalf := by
  rintro ⟨-, Vs, h⟩
  have h0 := (h 0).1 (by norm_num [ifdHalf])
  have h1 := (h 1).1 (by norm_num [ifdHalf])
  norm_num [ifdPayoff, ifdHalf] at h0 h1
  linarith

-- The theorem applies: against `p = (1/2, 1/2)`, the IFD earns more than `p` itself ...
example :
    ∑ i, ifdHalf i * ifdPayoff i (ifdHalf i * 1) < ∑ i, ifdStar i * ifdPayoff i (ifdHalf i * 1) :=
  ifd_isESS 1 one_pos ifdPayoff ifdPayoff_strictAntiOn ifdStar ifdStar_isIFD ifdHalf
    ifdHalf_isMixed ifdHalf_ne_ifdStar

-- ... namely `4/3` against `5/4`.
example : ∑ i, ifdHalf i * ifdPayoff i (ifdHalf i * 1) = 5 / 4 ∧
    ∑ i, ifdStar i * ifdPayoff i (ifdHalf i * 1) = 4 / 3 := by
  constructor <;> norm_num [ifdPayoff, ifdHalf, ifdStar, Fin.sum_univ_two]

-- An IFD with an unoccupied patch that pays exactly `V*` at density `0`: with payoffs
-- `V₀(x) = 2 - x` and `V₁(x) = 1 - x` at `M = 1`, `(1, 0)` is an IFD, and
-- `V* = V₀(1) = 1 = V₁(0)`.
private noncomputable def ifdPayoffTie : Fin 2 → ℝ → ℝ :=
  ![fun x => 2 - x, fun x => 1 - x]

private lemma ifdPayoffTie_strictAntiOn (i : Fin 2) :
    StrictAntiOn (ifdPayoffTie i) (Set.Ici 0) := by
  intro a _ b _ hab
  fin_cases i <;> simp [ifdPayoffTie] <;> linarith

private lemma isIFD_tie : IsIFD 1 ifdPayoffTie ![1, 0] := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, 1,
    fun i => ?_⟩
  fin_cases i <;> norm_num [ifdPayoffTie]

example :
    ∑ i, ifdHalf i * ifdPayoffTie i (ifdHalf i * 1) <
      ∑ i, (![1, 0] : Fin 2 → ℝ) i * ifdPayoffTie i (ifdHalf i * 1) := by
  refine ifd_isESS 1 one_pos ifdPayoffTie ifdPayoffTie_strictAntiOn _ isIFD_tie ifdHalf
    ifdHalf_isMixed fun h => ?_
  have h0 := congr_fun h 0
  norm_num [ifdHalf] at h0

-- `0 < M` is needed: at `M = 0` every patch pays `Vᵢ(0) = 2`, so `(2/3, 1/3)` is still an IFD,
-- but `(1/2, 1/2)` earns as much against itself as the IFD does.
example : IsIFD 0 ifdPayoff ifdStar ∧
    ∑ i, ifdHalf i * ifdPayoff i (ifdHalf i * 0) =
      ∑ i, ifdStar i * ifdPayoff i (ifdHalf i * 0) := by
  refine ⟨⟨ifdStar_isIFD.1, 2, fun i => ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [ifdPayoff]
  · norm_num [ifdPayoff, ifdHalf, ifdStar, Fin.sum_univ_two]

-- Strict decrease is needed: with the constant payoffs `0`, which are not strictly decreasing,
-- `(2/3, 1/3)` is an IFD at `M = 1`, and `(1/2, 1/2)` earns as much against itself as the IFD
-- does, namely `0`.
private def ifdPayoffZero : Fin 2 → ℝ → ℝ := fun _ _ => 0

example : ¬ StrictAntiOn (ifdPayoffZero 0) (Set.Ici 0) ∧ IsIFD 1 ifdPayoffZero ifdStar ∧
    ∑ i, ifdHalf i * ifdPayoffZero i (ifdHalf i * 1) =
      ∑ i, ifdStar i * ifdPayoffZero i (ifdHalf i * 1) := by
  refine ⟨fun h => ?_, ⟨ifdStar_isIFD.1, 0, fun _ => ⟨fun _ => rfl, fun _ => le_rfl⟩⟩,
    by simp [ifdPayoffZero]⟩
  exact lt_irrefl _ (@h 0 (Set.mem_Ici.2 le_rfl) 1 (Set.mem_Ici.2 zero_le_one) zero_lt_one)

-- The IFD hypothesis is needed: `(1/2, 1/2)` is a distribution but no IFD at `M = 1`, and
-- against `p = (2/3, 1/3)`, at which both patches pay `4/3`, it earns `4/3`, as much as `p`
-- itself.
example : IsMixed ifdHalf ∧ ¬ IsIFD 1 ifdPayoff ifdHalf ∧
    ∑ i, ifdStar i * ifdPayoff i (ifdStar i * 1) =
      ∑ i, ifdHalf i * ifdPayoff i (ifdStar i * 1) :=
  ⟨ifdHalf_isMixed, not_ifdHalf_isIFD, by
    norm_num [ifdPayoff, ifdHalf, ifdStar, Fin.sum_univ_two]⟩

-- `∑ pᵢ = 1` is needed: at `M = 1`, `p = (1, 1)` is nonnegative and differs from the IFD
-- `(2/3, 1/3)`, but earns `1` against itself, more than the `2/3` that the IFD earns against it.
example : ¬ (∑ i, (![1, 1] : Fin 2 → ℝ) i * ifdPayoff i ((![1, 1] : Fin 2 → ℝ) i * 1) <
    ∑ i, ifdStar i * ifdPayoff i ((![1, 1] : Fin 2 → ℝ) i * 1)) := by
  norm_num [ifdPayoff, ifdStar, Fin.sum_univ_two]

-- `pᵢ ≥ 0` is needed: with the strictly decreasing payoffs `V₀(x) = 3 - x` and `V₁(x) = 1 - x`
-- at `M = 1`, `(1, 0)` is an IFD, with `V* = 2 > V₁(0) = 1`, and `p = (5/4, -1/4)`, which sums to
-- `1`, earns `15/8` against itself, more than the `7/4` that the IFD earns against it.
private noncomputable def ifdPayoffGap : Fin 2 → ℝ → ℝ :=
  ![fun x => 3 - x, fun x => 1 - x]

private noncomputable def ifdNeg : Fin 2 → ℝ := ![5 / 4, -1 / 4]

example : (∀ i, StrictAntiOn (ifdPayoffGap i) (Set.Ici 0)) ∧ IsIFD 1 ifdPayoffGap ![1, 0] ∧
    ∑ i, ifdNeg i = 1 ∧ ∑ i, ifdNeg i * ifdPayoffGap i (ifdNeg i * 1) = 15 / 8 ∧
    ∑ i, (![1, 0] : Fin 2 → ℝ) i * ifdPayoffGap i (ifdNeg i * 1) = 7 / 4 := by
  refine ⟨fun i a _ b _ hab => ?_, ⟨⟨fun i => by fin_cases i <;> norm_num, by
    norm_num [Fin.sum_univ_two]⟩, 2, fun i => ?_⟩, ?_, ?_, ?_⟩
  · fin_cases i <;> simp [ifdPayoffGap] <;> linarith
  · fin_cases i <;> norm_num [ifdPayoffGap]
  · norm_num [ifdNeg, Fin.sum_univ_two]
  · norm_num [ifdNeg, ifdPayoffGap, Fin.sum_univ_two]
  · norm_num [ifdNeg, ifdPayoffGap, Fin.sum_univ_two]
