/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for the top-cut routing bound

These tests exhibit bijective and non-injective routings onto a two-arc cut, derive integer
bounds for two, three and four paths, exclude an arc outside the cut, and rule out routing two paths
onto three cut arcs.

Source: K. Kloster, P. Kuinke, M. P. O'Brien, F. Reidl, F. Sánchez Villaamil, B. D. Sullivan and
A. van der Poel, *A practical fpt algorithm for Flow Decomposition and transcript assembly*,
arXiv:1706.07851 (v3, 2017), Lemma 4 (and its proof),
<https://doi.org/10.48550/arXiv.1706.07851>.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow

open Domains.Biology.ComputationalBiology.FlowDecomposition
open Domains.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow

private def head (e : Fin 3) : Fin 2 := if e = 2 then 0 else 1

example : IsRouting (fun _ : Fin 3 => (0 : Fin 2)) head Fin.val 1 ![0, 1] := by
  constructor
  · intro j
    fin_cases j <;> simp [topCut, head]
  · intro e he
    fin_cases e
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · simp [topCut, head] at he

example : IsRouting (fun _ : Fin 3 => (0 : Fin 2)) head Fin.val 1 ![0, 1, 0] := by
  constructor
  · intro j
    fin_cases j <;> simp [topCut, head]
  · intro e he
    fin_cases e
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · simp [topCut, head] at he

open Classical in
example : (Finset.univ.filter fun g : Fin 2 → Fin 3 =>
    IsRouting (fun _ => (0 : Fin 2)) head Fin.val 1 g).card ≤ 2 := by
  have h := card_routings_le_sqrt_mul_pow (fun _ : Fin 3 => (0 : Fin 2))
    head Fin.val 1 2 (by omega)
  have hs : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    norm_num
  have hlt : ((Finset.univ.filter fun g : Fin 2 → Fin 3 =>
      IsRouting (fun _ => (0 : Fin 2)) head Fin.val 1 g).card : ℝ) < 3 := by
    norm_num at h
    nlinarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

open Classical in
example : (Finset.univ.filter fun g : Fin 3 → Fin 3 =>
    IsRouting (fun _ => (0 : Fin 2)) head Fin.val 1 g).card ≤ 12 := by
  have h := card_routings_le_sqrt_mul_pow (fun _ : Fin 3 => (0 : Fin 2))
    head Fin.val 1 3 (by omega)
  have hs : Real.sqrt 3 ≤ (7 / 4 : ℝ) := by
    apply (Real.sqrt_le_left (by norm_num)).mpr
    norm_num
  have hlt : ((Finset.univ.filter fun g : Fin 3 → Fin 3 =>
      IsRouting (fun _ => (0 : Fin 2)) head Fin.val 1 g).card : ℝ) < 13 := by
    norm_num at h
    nlinarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

private def headFour (e : Fin 5) : Fin 2 := if e = 4 then 0 else 1

example : IsRouting (fun _ : Fin 5 => (0 : Fin 2)) headFour Fin.val 1 ![0, 1, 2, 3] := by
  constructor
  · intro j
    fin_cases j <;> simp [topCut, headFour]
  · intro e he
    fin_cases e
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · simp [topCut, headFour] at he

open Classical in
example : (Finset.univ.filter fun g : Fin 4 → Fin 5 =>
    IsRouting (fun _ => (0 : Fin 2)) headFour Fin.val 1 g).card ≤ 90 := by
  have h := card_routings_le_sqrt_mul_pow (fun _ : Fin 5 => (0 : Fin 2))
    headFour Fin.val 1 4 (by omega)
  have hlt : ((Finset.univ.filter fun g : Fin 4 → Fin 5 =>
      IsRouting (fun _ => (0 : Fin 2)) headFour Fin.val 1 g).card : ℝ) < 91 := by
    have hs : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num at h
    rw [hs] at h
    linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

example : ¬ IsRouting (fun _ : Fin 3 => (0 : Fin 2)) head Fin.val 1 ![0, 2] := by
  intro h
  have hm := h.1 1
  simp [topCut, head] at hm

example (g : Fin 2 → Fin 3) :
    ¬ IsRouting (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) Fin.val 1 g := by
  intro h
  have hsurj : Function.Surjective g := fun e => h.2 e (by simp [topCut])
  have hc := Fintype.card_le_of_surjective g hsurj
  norm_num at hc

end DomainsTest.Biology.ComputationalBiology.KFlowDecompositionCardRoutingsLeSqrtMulPow
