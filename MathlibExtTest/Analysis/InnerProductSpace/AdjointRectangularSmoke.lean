/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Analysis.InnerProductSpace.Adjoint.Restrict
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Tactic.NormNum

/-!
# A nonreal rectangular adjoint restriction

The map from the canonical Hilbert space `ℂ²` to `ℂ³` sends `(u,v)` to `(iu,0,0)`.
Its source and target restrictions use the proper closed first-coordinate subspaces.
The ambient and restricted adjoints send the first coordinate to `-i` times that coordinate.
The norms and inner products are inherited from the canonical `WithLp 2` products.
-/

noncomputable section

open scoped InnerProductSpace

namespace MathlibExtTest.AdjointRectangular

private abbrev H₂ := WithLp 2 (ℂ × ℂ)
private abbrev H₃ := WithLp 2 (ℂ × H₂)
private abbrev sourceAxis := (WithLp.sndL 2 ℂ ℂ ℂ).ker
private abbrev targetAxis := (WithLp.sndL 2 ℂ ℂ H₂).ker

private def rectangular : H₂ →L[ℂ] H₃ :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ H₂).symm : ℂ × H₂ →L[ℂ] H₃) ∘L
    (Complex.I • WithLp.fstL 2 ℂ ℂ ℂ).prod 0

private def reverse : H₃ →L[ℂ] H₂ :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm : ℂ × ℂ →L[ℂ] H₂) ∘L
    (-Complex.I • WithLp.fstL 2 ℂ ℂ H₂).prod 0

private theorem rectangular_adjoint : rectangular.adjoint = reverse := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro y x
  change ⟪-Complex.I * y.fst, x.fst⟫_ℂ + ⟪(0 : ℂ), x.snd⟫_ℂ =
    ⟪y.fst, Complex.I * x.fst⟫_ℂ + ⟪y.snd, (0 : H₂)⟫_ℂ
  simp [RCLike.inner_apply, mul_assoc, mul_comm, mul_left_comm]

private theorem forward_mem : ∀ x ∈ sourceAxis, rectangular x ∈ targetAxis := by
  intro x _
  rfl

private theorem adjoint_mem : ∀ y ∈ targetAxis, rectangular.adjoint y ∈ sourceAxis := by
  intro y _
  rw [rectangular_adjoint]
  rfl

example : CompleteSpace sourceAxis ∧ CompleteSpace targetAxis :=
  ⟨inferInstance, inferInstance⟩

example : sourceAxis ≠ ⊤ ∧ targetAxis ≠ ⊤ := by
  constructor
  · intro h
    have hm : WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)) ∈ sourceAxis := by
      rw [h]
      exact Submodule.mem_top
    change (1 : ℂ) = 0 at hm
    norm_num at hm
  · intro h
    have hm : WithLp.toLp 2 ((0 : ℂ), WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))) ∈
        targetAxis := by
      rw [h]
      exact Submodule.mem_top
    change WithLp.toLp 2 ((1 : ℂ), (0 : ℂ)) = (0 : H₂) at hm
    have hfirst := congrArg (WithLp.fstL 2 ℂ ℂ ℂ) hm
    change (1 : ℂ) = 0 at hfirst
    norm_num at hfirst

example (z : ℂ) :
    (rectangular.restrict forward_mem ⟨WithLp.toLp 2 (z, (0 : ℂ)), rfl⟩ : H₃) =
      WithLp.toLp 2 (Complex.I * z, (0 : H₂)) := rfl

example (z : ℂ) :
    (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := sourceAxis) (F := targetAxis)
      (rectangular.restrict forward_mem)
      (⟨WithLp.toLp 2 (z, (0 : H₂)), rfl⟩ : targetAxis)).val =
        WithLp.toLp 2 (-Complex.I * z, (0 : ℂ)) := by
  rw [ContinuousLinearMap.adjoint_restrict rectangular forward_mem adjoint_mem]
  change rectangular.adjoint (WithLp.toLp 2 (z, (0 : H₂))) = _
  rw [rectangular_adjoint]
  rfl

end MathlibExtTest.AdjointRectangular
