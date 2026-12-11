/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SimplicialSet.ClassifyingOrbitHomology
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.GroupTheory.Perm.Sign

/-! # Checks on homogeneous simplices and the finite cyclic obstruction -/

open CategoryTheory Limits SSet
open scoped Simplicial

noncomputable section

namespace ClassifyingOrbitTest

private abbrev G := Equiv.Perm (Fin 3)
private abbrev s : G := Equiv.swap 0 1
private abbrev t : G := Equiv.swap 1 2
private abbrev v : Fin 3 → G := ![1, s, t]

-- Simultaneous left translation preserves the long edge of this triangle. Right translation
-- of that same edge need not preserve it: s and t do not commute.
example :
    (classifyingOrbit G).δ 1 (classifyingOrbitSimplex G (fun i => s * v i)) =
      classifyingOrbitSimplex G ![1, t] ∧
    classifyingOrbitSimplex G ![s, t * s] ≠ classifyingOrbitSimplex G ![1, t] := by
  constructor
  · rw [classifyingOrbitSimplex_face]
    apply (classifyingOrbitSimplex_eq_iff G _ _).mpr
    exact ⟨s, fun i => by fin_cases i <;> rfl⟩
  · intro e
    obtain ⟨u, hu⟩ := (classifyingOrbitSimplex_eq_iff G _ _).mp e
    have h₀ : u * 1 = s := hu 0
    have h₁ : u * t = t * s := hu 1
    rw [mul_one] at h₀
    rw [h₀] at h₁
    exact (by decide : s * t ≠ t * s) h₁

-- Repeating a vertex gives the degenerate identity edge; this is not the edge labelled by t.
example :
    let e := (classifyingOrbit G).σ 0 (classifyingOrbitSimplex G (fun _ : Fin 1 => s))
    e = classifyingOrbitSimplex G ![1, 1] ∧ e ≠ classifyingOrbitSimplex G ![1, t] := by
  intro e
  have h : e = classifyingOrbitSimplex G ![1, 1] := by
    dsimp only [e]
    rw [classifyingOrbitSimplex_degeneracy]
    exact (classifyingOrbitSimplex_eq_iff G _ _).mpr ⟨s, fun i => by fin_cases i <;> simp⟩
  refine ⟨h, fun he => ?_⟩
  obtain ⟨u, hu⟩ := (classifyingOrbitSimplex_eq_iff G _ _).mp (h.symm.trans he)
  have h₀ : u * 1 = 1 := hu 0
  have h₁ : u * t = 1 := hu 1
  rw [mul_one] at h₀
  rw [h₀, one_mul] at h₁
  exact (by decide : t ≠ 1) h₁

-- The order-six model has a class of exact additive order six in degree seven, but
-- the whole degree-eight homology object vanishes. Nonzero need not mean free.
private abbrev C₆ := Multiplicative (ZMod 6)
private instance : Nontrivial C₆ := ZMod.nontrivial_iff.mpr (by decide : 6 ≠ 1)
private abbrev Z := ModuleCat.of ℤ ℤ

example : (∃ a : ↥((classifyingOrbit C₆).homology Z 7 : ModuleCat ℤ), addOrderOf a = 6) ∧
    IsZero ((classifyingOrbit C₆).homology Z 8) := by
  have card : Nat.card C₆ = 6 := Nat.card_zmod 6
  let e := (classifyingOrbitCyclicOddIso C₆ 3).toLinearEquiv.toAddEquiv
  refine ⟨⟨e.symm 1, ?_⟩, isZero_classifyingOrbitCyclicEven C₆ 3⟩
  exact (e.symm.addOrderOf_eq _).trans ((ZMod.addOrderOf_one _).trans card)

-- The identity cannot factor up to simplicial homotopy through even a filled 3-simplex.
example (i : classifyingOrbit C₆ ⟶ Δ[3]) (r : Δ[3] ⟶ classifyingOrbit C₆) :
    ¬ Nonempty (SSet.Homotopy (i ≫ r) (𝟙 _)) :=
  not_dominated_classifyingOrbit C₆ _ 4 i r

end ClassifyingOrbitTest
