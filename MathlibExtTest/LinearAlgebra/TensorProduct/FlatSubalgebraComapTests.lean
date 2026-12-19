/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FlatSubalgebraComap
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NormNum

/-!
# Inverse image of a diagonal under a product projection

The projection `(ℚ × ℚ) × ℚ → ℚ × ℚ` forgets the last coordinate. Over the
coefficient algebra `ℚ × ℚ`, a tensor with diagonal projected coordinates still
has diagonal values, whereas a tensor with unequal projected coordinates does not.
-/

open scoped TensorProduct

noncomputable section

namespace FlatSubalgebraComapTests

private abbrev D := ℚ × ℚ
private abbrev A := D × ℚ
private abbrev B := ℚ × ℚ

private abbrev g : A →ₐ[ℚ] D := AlgHom.fst ℚ D ℚ
private abbrev U : Subalgebra ℚ D := (AlgHom.fst ℚ ℚ ℚ).equalizer (AlgHom.snd ℚ ℚ ℚ)

private abbrev inclusion (V : Subalgebra ℚ D) : B ⊗[ℚ] V →ₐ[B] B ⊗[ℚ] D :=
  Algebra.TensorProduct.map (AlgHom.id B B) V.val

private abbrev inclusionComap : B ⊗[ℚ] U.comap g →ₐ[B] B ⊗[ℚ] A :=
  Algebra.TensorProduct.map (AlgHom.id B B) (U.comap g).val

private abbrev extended : B ⊗[ℚ] A →ₐ[B] B ⊗[ℚ] D :=
  Algebra.TensorProduct.map (AlgHom.id B B) g

private def read (f : D →ₐ[ℚ] ℚ) : B ⊗[ℚ] D →ₐ[B] B :=
  (Algebra.TensorProduct.rid ℚ B B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B B) f)

private abbrev readFirst := read (AlgHom.fst ℚ ℚ ℚ)
private abbrev readSecond := read (AlgHom.snd ℚ ℚ ℚ)

example : ¬ Function.Injective g := by
  intro h
  have h' : (((2, 2), 5) : A) = ((2, 2), 0) := h rfl
  have hlast := congrArg Prod.snd h'
  norm_num at hlast

example : U ≠ ⊤ := by
  intro h
  have hm : ((2, 3) : D) ∈ U := h ▸ (by trivial : ((2, 3) : D) ∈ (⊤ : Subalgebra ℚ D))
  change (2 : ℚ) = 3 at hm
  norm_num at hm

private def coefficient : B := (3, 5)
private def good : B ⊗[ℚ] A := coefficient ⊗ₜ[ℚ] (((2, 2), 7) : A)
private def bad : B ⊗[ℚ] A := coefficient ⊗ₜ[ℚ] (((2, 4), 7) : A)

/-- The source inverse image and the target diagonal have explicit tensor witnesses. -/
example : good ∈ inclusionComap.range ∧ extended good ∈ (inclusion U).range ∧
    readFirst (extended good) = (6, 10) ∧ readSecond (extended good) = (6, 10) := by
  refine ⟨⟨coefficient ⊗ₜ[ℚ] ⟨((2, 2), 7), rfl⟩, rfl⟩,
    ⟨coefficient ⊗ₜ[ℚ] ⟨(2, 2), rfl⟩, rfl⟩, ?_, ?_⟩
  all_goals
    apply Prod.ext
    · change (2 : ℚ) * 3 = 6
      norm_num
    · change (2 : ℚ) * 5 = 10
      norm_num

private theorem diagonal_reads (z : B ⊗[ℚ] U) :
    readFirst (inclusion U z) = readSecond (inclusion U z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b s => exact congrArg (fun q : ℚ ↦ q • b) s.property
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem comap_reads (z : B ⊗[ℚ] U.comap g) :
    readFirst (extended (inclusionComap z)) = readSecond (extended (inclusionComap z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul b s =>
    have h : (g s.val).1 = (g s.val).2 := s.property
    exact congrArg (fun q : ℚ ↦ q • b) h
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The off-diagonal tensor gives two different native evaluations and is excluded
from both the source inverse-image range and the target diagonal range. -/
example : readFirst (extended bad) = (6, 10) ∧ readSecond (extended bad) = (12, 20) ∧
    extended bad ∉ (inclusion U).range ∧ bad ∉ inclusionComap.range := by
  have hfirst : readFirst (extended bad) = (6, 10) := by
    apply Prod.ext
    · change (2 : ℚ) * 3 = 6
      norm_num
    · change (2 : ℚ) * 5 = 10
      norm_num
  have hsecond : readSecond (extended bad) = (12, 20) := by
    apply Prod.ext
    · change (4 : ℚ) * 3 = 12
      norm_num
    · change (4 : ℚ) * 5 = 20
      norm_num
  have hout : extended bad ∉ (inclusion U).range := by
    rintro ⟨z, hz⟩
    have h := diagonal_reads z
    change inclusion U z = extended bad at hz
    rw [hz, hfirst, hsecond] at h
    have hcoord := congrArg Prod.fst h
    norm_num at hcoord
  refine ⟨hfirst, hsecond, hout, ?_⟩
  rintro ⟨z, hz⟩
  change inclusionComap z = bad at hz
  have h := comap_reads z
  rw [hz, hfirst, hsecond] at h
  have hcoord := congrArg Prod.fst h
  norm_num at hcoord

example : inclusionComap.range = (inclusion U).range.comap extended :=
  Subalgebra.range_tensorProduct_map_comap g U

end FlatSubalgebraComapTests
