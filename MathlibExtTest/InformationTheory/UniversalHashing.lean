/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniversalHashing
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Tests for universal field hashing

A four-bit field representation and a three-coordinate projection give fibers of
size two. The tests cover the strict length threshold, three allowed hash lengths,
and the conditional entropy bound below one bit.

Source: T. Holenstein, "Pseudorandom Generators from One-Way Functions: A Simple
Construction for Any Hardness", TCC 2006, Section 3.1, equation (1), and Section 4,
equations (4) and (5), Lemma 3 and its proof.
-/

namespace MathlibExtTest.InformationTheory.UniversalHashing

open MathlibExt.Complexity.AffineHash (Bits)
open _root_.InformationTheory _root_.InformationTheory.UniversalHashing
open Cslib.Probability.PMF (uniformOfFintype)
open scoped BigOperators

private noncomputable def repr : GaloisField 2 4 ≃ₗ[ZMod 2] Bits 4 :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [GaloisField.finrank 2 (by decide), Module.finrank_pi, Fintype.card_fin])

private def projection (x : Bits 4) : Bits 3 := fun j => x (Fin.castLE (by decide) j)

private def fiberEquiv (x : Bits 4) : {y : Bits 4 // projection y = projection x} ≃ ZMod 2 where
  toFun y := y.val 3
  invFun b := ⟨fun j => if hj : j.val < 3 then x j else b, by
    funext j
    simp [projection, j.isLt]⟩
  left_inv y := by
    apply Subtype.ext
    funext j
    by_cases hj : j.val < 3
    · simp only [hj, dite_true]
      exact (congrFun y.property ⟨j.val, hj⟩).symm
    · have he : j = 3 := Fin.ext (by omega)
      subst j
      simp
  right_inv b := by simp

open Classical in
private theorem fiberSize_projection (x : Bits 4) : fiberSize projection x = 2 := by
  rw [fiberSize, ← Fintype.card_subtype, Fintype.card_congr (fiberEquiv x), ZMod.card]

private theorem shortLengthExcluded (x : Bits 4) :
    ¬ Real.logb 2 (fiberSize projection x) < (1 : ℝ) := by
  rw [fiberSize_projection]
  norm_num [Real.logb_self_eq_one]

private theorem lengthBounds (x : Bits 4) :
    ambiguityProbability projection (truncatedProduct repr ⟨1, by decide⟩)
      (uniformOfFintype (Bits 4)) x ≤ 1 / 2 ∧
    ambiguityProbability projection (truncatedProduct repr ⟨2, by decide⟩)
      (uniformOfFintype (Bits 4)) x ≤ 1 / 4 ∧
    ambiguityProbability projection (truncatedProduct repr ⟨3, by decide⟩)
      (uniformOfFintype (Bits 4)) x ≤ 1 / 8 := by
  have h := (universalHashingIsolationEntropy repr projection).1
  have h₂ := h x ⟨1, by decide⟩ (by rw [fiberSize_projection]; norm_num [Real.logb_self_eq_one])
  have h₃ := h x ⟨2, by decide⟩ (by rw [fiberSize_projection]; norm_num [Real.logb_self_eq_one])
  have h₄ := h x ⟨3, by decide⟩ (by rw [fiberSize_projection]; norm_num [Real.logb_self_eq_one])
  norm_num [fiberSize_projection, Real.logb_self_eq_one] at h₂ h₃ h₄
  exact ⟨h₂, h₃, h₄⟩

private theorem entropyBound : finiteConditionalEntropy (fieldLaw repr projection) ≤ 3 / 4 := by
  have h := (universalHashingIsolationEntropy repr projection).2
  have hs : ∑ x : Bits 4, ((uniformOfFintype (Bits 4)) x).toReal = 1 := by
    simp [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv]
  norm_num [fiberSize_projection, Real.logb_self_eq_one, hs] at h
  exact h

end MathlibExtTest.InformationTheory.UniversalHashing
