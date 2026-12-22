/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.AssociatedCover
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.ZMod

/-! # A three-color local system, and a nondiscrete associated bundle over the same circle -/

open AssociatedCover Function Set
open scoped unitInterval
noncomputable section
namespace AssociatedCircleTest

private abbrev D := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))
private abbrev base := AddCircle (1 : ℝ)
private theorem cover : IsQuotientCoveringMap ((↑) : ℝ → base) D :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _
private abbrev integer := AddSubgroup.zmultiplesEquivInt (show (1 : ℝ) ≠ 0 from one_ne_zero)
private def shift : D := Multiplicative.ofAdd (integer.symm 1)
private def color : D →* Multiplicative (ZMod 3) :=
  ((Int.castAddHom (ZMod 3)).comp integer.toAddMonoidHom).toMultiplicative
local instance instColorAction : MulAction D (ZMod 3) where
  smul g x := (color g).toAdd + x
  one_smul x := by change (color 1).toAdd + x = x; simp
  mul_smul g h x := by
    change (color (g * h)).toAdd + x = (color g).toAdd + ((color h).toAdd + x)
    rw [map_mul]; exact add_assoc ..
local instance instColorContinuous : ContinuousConstSMul D (ZMod 3) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩
private lemma color_shift : (color shift).toAdd = 1 := by
  change ((integer (integer.symm 1) : ℤ) : ZMod 3) = 1; simp
private lemma shift_zero : shift • (0 : ℝ) = 1 := by
  change ((integer.symm 1).val : ℝ) + 0 = 1; simp [integer]

-- Forward transport over one positive turn sends 0 to 2, not to 1. The associated
-- projection is a covering, although three full turns act trivially on every color.
example : let γ := AddCircle.zsmulLoop (1 : ℝ) 0 1
    let v (i : ZMod 3) := fiberChart cover (0 : ℝ) i
    (discreteCover (F := ZMod 3) cover).monodromy (.mk γ) (v 0) = v 2 := by
  intro γ v
  let L : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hL : ((↑) : ℝ → base) ∘ L = γ := by
    funext t; change (t.val : base) = (AddCircle.zsmulLoop 1 0 1) t
    rw [AddCircle.zsmulLoop_apply]; simp
  have eq := monodromy_eq cover (0 : ℝ) (0 : ZMod 3) shift γ L hL rfl shift_zero.symm
  have inv : shift⁻¹ • (0 : ZMod 3) = 2 := by
    change (color shift⁻¹).toAdd + 0 = 2; rw [map_inv]; change -(color shift).toAdd + 0 = 2
    rw [color_shift]; decide
  simpa only [inv] using eq

-- A section would give a continuous, hence constant, equivariant map ℝ → ℤ/3.
example : ¬ ∃ s : C(base, Total D ℝ (ZMod 3)), ∀ b, projection cover (s b) = b := by
  rintro ⟨s, hs⟩
  obtain ⟨f, hf⟩ := (sectionsEquiv cover).symm ⟨s, hs⟩
  have same := f.continuous.isConst_of_preconnectedSpace (shift • (0 : ℝ)) 0
  rw [hf] at same; change (color shift).toAdd + f 0 = f 0 at same
  rw [color_shift] at same
  exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (add_right_cancel (same.trans (zero_add _).symm))

-- Replace the discrete colors by the real translation action itself. The identity
-- equivariant map gives a section, but now the bundle projection is not a covering.
example : (∃ s : C(base, Total D ℝ ℝ), (∀ b, projection cover (s b) = b) ∧
      ∀ e : ℝ, s (e : base) = point D e e) ∧ ¬IsCoveringMap (projection (F := ℝ) cover) := by
  let f : {f : C(ℝ, ℝ) // ∀ g : D, ∀ e, f (g • e) = g • f e} := ⟨.id _, fun _ _ ↦ rfl⟩
  have := cover.toContinuousConstSMul
  refine ⟨⟨_, (sectionsEquiv cover f).property, sectionsEquiv_apply cover f⟩, ?_⟩
  intro h; have := (covering_iff_discrete cover).mp h
  have eq := (continuous_id : Continuous (id : ℝ → ℝ)).isConst_of_preconnectedSpace 0 1
  exact zero_ne_one eq

end AssociatedCircleTest

namespace AssociatedCosetTest

private abbrev S := Equiv.Perm (Fin 3)
local instance instPermTopology : TopologicalSpace S := ⊥
local instance instPermDiscrete : DiscreteTopology S := ⟨rfl⟩
local instance instPermContinuous : ContinuousConstSMul S S :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩
private abbrev H := MulAction.stabilizer S (0 : Fin 3)
private def cycle : S := Equiv.swap 0 1 * Equiv.swap 1 2

-- The stabilizer of 0 is not normal in S₃. For a genuine three-cycle, forgetting
-- the inverse in the coset formula would give a different subgroup orbit.
example : (cosetHomeomorph (E := S) H).symm (point S (1 : S) (cycle : S ⧸ H)) =
      Quotient.mk _ cycle⁻¹ ∧
    (cosetHomeomorph (E := S) H).symm (point S (1 : S) (cycle : S ⧸ H)) ≠
      Quotient.mk _ cycle := by
  have e := cosetHomeomorph_symm_point (E := S) H (1 : S) cycle
  change _ = Quotient.mk _ (cycle⁻¹ * 1) at e
  rw [mul_one] at e; refine ⟨e, ?_⟩; rw [e]; intro bad
  obtain ⟨k, hk⟩ := Quotient.exact bad
  change k.val * cycle = cycle⁻¹ at hk
  have kv := eq_mul_inv_of_mul_eq hk
  have hz : k.val (0 : Fin 3) = 0 := k.property
  rw [kv] at hz
  exact (by decide : (cycle⁻¹ * cycle⁻¹) (0 : Fin 3) ≠ 0) hz

end AssociatedCosetTest
