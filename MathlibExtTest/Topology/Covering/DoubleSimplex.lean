/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.DoubleSimplex

public noncomputable section

open CategoryTheory DoubleCover DoubleCover.Exchange
open scoped Simplicial

namespace DoubleCoverTest

abbrev upstairs := TopCat.of Bool
abbrev downstairs := TopCat.of Unit
abbrev p : upstairs ⟶ downstairs := TopCat.ofHom ⟨fun _ => (), continuous_const⟩

private def flip : Bool ≃ₜ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv b := by cases b <;> rfl
  right_inv b := by cases b <;> rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

def data : Exchange p where
  covering := IsCoveringMap.of_discreteTopology _
  sheets x := by
    let e : p ⁻¹' {x} ≃ Bool := ⟨Subtype.val, fun b => ⟨b, Subsingleton.elim _ _⟩,
      fun _ => rfl, fun _ => rfl⟩
    exact (Nat.card_congr e).trans (by simp)
  swap := ⟨flip, rfl⟩
  free b := by cases b <;> decide

abbrev constSimplex (n : ℕ) (b : Bool) : simplex upstairs n :=
  (upstairs.toSSetObjEquiv _).symm (ContinuousMap.const _ b)

lemma mate_const (n : ℕ) (b : Bool) : data.mate (constSimplex n b) = constSimplex n (!b) := by
  apply (upstairs.toSSetObjEquiv _).injective
  ext t
  rw [TopCat.toSSetObjEquiv_map_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  cases b <;> rfl

-- Every lift of this actual singular 3-simplex is constant in exactly one of the two sheets.
example (s : simplex upstairs 3) (h : project p s = project p (constSimplex 3 true)) :
    s = constSimplex 3 true ∨ s = constSimplex 3 false := by
  simpa only [mate_const, Bool.not_true] using data.simplex_pair h.symm

-- Evaluation at a vertex distinguishes the lifts even for a degenerate 3-simplex.
example : constSimplex 3 false ≠ constSimplex 3 true := by
  simpa only [mate_const, Bool.not_true] using data.mate_ne (constSimplex 3 true)

end DoubleCoverTest
