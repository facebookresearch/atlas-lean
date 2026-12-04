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
example : ¬ IsIFD 1 ifdPayoff ifdHalf := by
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
private noncomputable def ifdPayoff' : Fin 2 → ℝ → ℝ :=
  ![fun x => 2 - x, fun x => 1 - x]

private lemma ifdPayoff'_strictAntiOn (i : Fin 2) : StrictAntiOn (ifdPayoff' i) (Set.Ici 0) := by
  intro a _ b _ hab
  fin_cases i <;> simp [ifdPayoff'] <;> linarith

private lemma isIFD_boundary : IsIFD 1 ifdPayoff' ![1, 0] := by
  refine ⟨⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, 1,
    fun i => ?_⟩
  fin_cases i <;> norm_num [ifdPayoff']

example :
    ∑ i, ifdHalf i * ifdPayoff' i (ifdHalf i * 1) <
      ∑ i, (![1, 0] : Fin 2 → ℝ) i * ifdPayoff' i (ifdHalf i * 1) := by
  refine ifd_isESS 1 one_pos ifdPayoff' ifdPayoff'_strictAntiOn _ isIFD_boundary ifdHalf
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
example : IsIFD 1 (fun _ _ => (0 : ℝ)) ifdStar ∧ ¬ StrictAntiOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici 0) ∧
    ∑ i, ifdHalf i * (0 : ℝ) = ∑ i, ifdStar i * (0 : ℝ) := by
  refine ⟨⟨ifdStar_isIFD.1, 0, fun _ => ⟨fun _ => rfl, fun _ => le_rfl⟩⟩, fun h => ?_, by simp⟩
  have := h (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_lt_one
  exact lt_irrefl _ this

-- `∑ pᵢ = 1` is needed: at `M = 1`, `p = (1, 1)` is nonnegative and differs from the IFD
-- `(2/3, 1/3)`, but earns `1` against itself, more than the `2/3` that the IFD earns against it.
example : ¬ (∑ i, (![1, 1] : Fin 2 → ℝ) i * ifdPayoff i ((![1, 1] : Fin 2 → ℝ) i * 1) <
    ∑ i, ifdStar i * ifdPayoff i ((![1, 1] : Fin 2 → ℝ) i * 1)) := by
  norm_num [ifdPayoff, ifdStar, Fin.sum_univ_two]
