/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.CodedGraphAmplification
import Mathlib.Logic.Equiv.Fin.Basic

open Cslib.CodingTheory.CodedGraphAmplification MathlibExt.Combinatorics.SpectralExpander

private abbrev K4 := (⊤ : SimpleGraph (Fin 4))
private def ports (v : Fin 4) : Fin 3 ≃ K4.neighborSet v :=
  (finSuccAboveEquiv v).trans <| Equiv.subtypeEquivRight fun j ↦
    (ne_comm : j ≠ v ↔ v ≠ j).trans (SimpleGraph.top_adj v j).symm
private def outer (b : Bool) (i : Fin 4) : Bool := if i = 0 then false else b
private def inner (b : Bool) (k : Fin 3) : Bool := if k = 2 then false else b

-- Only three left vertices differ. Only two wires at each of these carry a difference.
-- With neighbors ordered by their labels, the six wires reach exactly three right vertices.
example : hammingDist (outer true) (outer false) = 3 ∧
    hammingDist (inner true) (inner false) = 2 ∧
    hammingDist (encode K4 ports ports outer inner true)
      (encode K4 ports ports outer inner false) = 3 := by decide

-- Use the spectral bound on the actual graph. The measured distance is 3/4, while the
-- estimate for ε=1/2 guarantees at least 1/6 for either order of the two distinct inputs.
example (x y : Bool) (hxy : x ≠ y) :
    (1 : ℝ) / 6 ≤ (hammingDist (encode K4 ports ports outer inner x)
      (encode K4 ports ports outer inner y) : ℝ) / 4 := by
  have hG : IsSpectralExpander K4 3 (1/3) := by
    have H := isSpectralExpander_top (V := Fin 4) (by simp)
    simp only [Fintype.card_fin] at H
    norm_num at H ⊢
    exact H
  have ho : ∀ x y : Bool, x ≠ y → hammingDist (outer x) (outer y) = 3 := by decide
  have hi : ∀ a b : Bool, a ≠ b → hammingDist (inner a) (inner b) = 2 := by decide
  have hs : (1 : ℝ)/3 ≤ (1/2)*Real.sqrt (3/4) := by
    have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3/4)
    nlinarith [Real.sqrt_nonneg (3/4)]
  have H := relativeDistance_le_encode K4 ports ports outer inner hG (by decide)
    (by norm_num : (0 : ℝ) < 3/4) (by norm_num : (0 : ℝ) ≤ 1/2) hs
    (fun x y h ↦ by rw [ho x y h, Fintype.card_fin]; norm_num)
    (δi := 2/3) (fun a b h ↦ by rw [hi a b h]; norm_num) hxy
  norm_num at H ⊢
  exact H
