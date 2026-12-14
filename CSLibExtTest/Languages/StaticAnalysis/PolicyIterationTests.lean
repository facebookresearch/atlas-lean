/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.PolicyIteration
import Mathlib.Data.EReal.Operations

/-! # Min-policy systems and downward policy iteration: regression probes

The one-coordinate system `f(x) = min(0, 1 + 2x)` on `EReal` of Costan et al., Remark 2, with the
two policies `x ↦ 0` and `x ↦ 1 + 2x`.
-/

open Cslib.StaticAnalysis

/-- The two local maps of `f(x) = min(0, 1 + 2x)`: `false` is `x ↦ 0`, `true` is `x ↦ 1 + 2x`. -/
private noncomputable def localMap : ∀ _ : Unit, Bool → (∀ _ : Unit, EReal) →o EReal
  | _, false => OrderHom.const _ 0
  | _, true =>
    ⟨fun x => 1 + (x () + x ()), fun _ _ h => add_le_add le_rfl (add_le_add (h ()) (h ()))⟩

/-- The map `f(x) = min(0, 1 + 2x)` on one coordinate. -/
private noncomputable def remarkMap (x : ∀ _ : Unit, EReal) : ∀ _ : Unit, EReal :=
  fun _ => (1 + (x () + x ())) ⊓ 0

private theorem remarkMap_rep : IsMinPolicyRepresentation remarkMap localMap := by
  refine ⟨fun _ => inferInstance, fun _ => inferInstance, fun x i => ?_⟩
  rw [iInf_bool_eq]
  rfl

/-- Some policy attains `f` at every point. -/
example (x : ∀ _ : Unit, EReal) : ∃ π : ∀ _ : Unit, Bool, policyHom localMap π x = remarkMap x :=
  exists_policyHom_eq remarkMap_rep x

/-- Downward min-policy iteration runs from every initial policy. -/
example (π₀ : ∀ _ : Unit, Bool) :
    ∃ (π : ℕ → ∀ _ : Unit, Bool) (x : ℕ → ∀ _ : Unit, EReal),
      π 0 = π₀ ∧ IsDownwardMinPolicyIteration remarkMap localMap π x :=
  exists_isDownwardMinPolicyIteration remarkMap_rep π₀

/-- The least fixed point of the policy `x ↦ 0` is `0`. -/
private theorem lfp_policyHom_false :
    OrderHom.lfp (policyHom localMap fun _ => false) = fun _ => (0 : EReal) :=
  (OrderHom.map_lfp (policyHom localMap fun _ => false)).symm

/-- Started from the policy `x ↦ 0`, the iteration stops at once at the fixed point `0` of `f`
(Costan et al., Remark 2). -/
example : IsDownwardMinPolicyIteration remarkMap localMap (fun _ _ => false)
    (fun _ _ => (0 : EReal)) := by
  have hfix : remarkMap (fun _ => (0 : EReal)) = fun _ => 0 := by
    funext i
    simp [remarkMap]
  intro k
  refine ⟨lfp_policyHom_false.symm, fun _ => rfl, fun h => absurd hfix h⟩
