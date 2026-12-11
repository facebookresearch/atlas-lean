/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.TwoStageReedSolomon
import Mathlib.Tactic

open Cslib.CodingTheory Cslib.CodingTheory.TwoStageRS Cslib.CodingTheory.Justesen Finset Module

namespace CSLibExtTest.Coding.TwoStageReedSolomon

private abbrev B := ZMod 2
private abbrev H := GaloisField 2 4
private abbrev F := GaloisField 2 2

private lemma repeat_weight (φ : F ≃ₗ[B] (Fin 2 → B)) (a : F) (ha : a ≠ 0) :
    2 ≤ hammingNorm (wozencraftEncode φ.toAddEquiv 1 a) := by
  have hw : 0 < hammingNorm (φ a) := hammingNorm_pos_iff.mpr (φ.map_ne_zero_iff.mpr ha)
  have h : hammingNorm (wozencraftEncode φ.toAddEquiv 1 a) =
      hammingNorm (φ a) + hammingNorm (φ a) := by
    simp only [hammingNorm, card_filter]
    rw [Fin.sum_univ_add]
    simp only [wozencraftEncode_left, Fin.natAdd_eq_addNat, wozencraftEncode_right, Units.val_one,
      one_mul]
    rfl
  omega

/-- **Two distinct Reed–Solomon alphabets in one binary code.** Use full length sixteen
over the field of sixteen elements, then full length four over the field of four elements.
Both polynomial dimensions are two. One slope-one Wozencraft map repeats the two bits of
its input, yielding binary length $256$, dimension $8$ and minimum distance at least $90$.
An outer constant regrouped to the middle coefficients $(0,1)$ evaluates to the middle node
itself, independently of the outer node. The last equality checks its actual output bits.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§10.5, Exercise 10.11, p. 197, asks for a general two-RS construction. This GF(16)-to-GF(4)
instance is supplied here: binary length 256, dimension 8, distance at least 90, and a checked
output after nontrivial regrouping. -/
public theorem unequal_fields :
    let H := GaloisField 2 4
    let F := GaloisField 2 2
    ∃ (x : Fin 16 ≃ H) (y : Fin 4 ≃ F) (e : H ≃ₗ[ZMod 2] (Fin 2 → F))
      (φ : F ≃ₗ[ZMod 2] (Fin 2 → ZMod 2)),
      let g := (wozencraftEncode φ.toAddEquiv 1).toZModLinearMap 2
      let E := encode x y 2 e g
      Fintype.card (Fin 16 × (Fin 4 × Fin 4)) = 256 ∧ finrank (ZMod 2) E.range = 8 ∧
        90 ≤ LinearCode.minDist E.range ∧ ∀ i j b,
          E ![e.symm ![0,1], 0] (i,j,b) = g (y j) b := by
  classical
  intro H F
  let x := ((Finite.equivFin H).trans (finCongr (GaloisField.card 2 4 (by decide)))).symm
  let y := ((Finite.equivFin F).trans (finCongr (GaloisField.card 2 2 (by decide)))).symm
  have hs : finrank B F = 2 := GaloisField.finrank 2 (by decide)
  let φ := LinearEquiv.ofFinrankEq F (Fin 2 → B) (hs.trans (Module.finrank_fin_fun B).symm)
  let e := LinearEquiv.ofFinrankEq H (Fin 2 → F) (R := B) (by
    rw [show finrank B H = 4 from GaloisField.finrank 2 (by decide), Module.finrank_pi_fintype]
    simp [hs])
  let g := (wozencraftEncode φ.toAddEquiv 1).toZModLinearMap 2
  have h := parameters x y x.injective y.injective (by decide : 2 ≤ 16) (by decide : 2 ≤ 4)
    e g (by decide : 0 < 2) (repeat_weight φ)
  refine ⟨x, y, e, φ, by simp, h.2.1.trans (by rw [hs]), h.2.2, ?_⟩
  intro i j b
  simp [encode_apply, Fin.sum_univ_two]

end CSLibExtTest.Coding.TwoStageReedSolomon
