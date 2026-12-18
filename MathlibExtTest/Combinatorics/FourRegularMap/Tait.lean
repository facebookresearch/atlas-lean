/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.FourRegularMap.SpanningTree

/-!
# Tests for face two-colourings, states and single-curve states

Two small four-regular maps, each with the face two-colouring whose dart `(v, 0)` is black.

* The theta map: two vertices joined by four parallel edges, edge `j` leaving vertex `0` at its
  dart `j` and vertex `1` at its dart `3 - j`. Its curve permutations have 4, 2, 2 and 4 orbits
  for the states `∅`, `{0}`, `{1}` and `{0, 1}`.
* The figure eight: one vertex with the two loops `(0, 0)–(0, 1)` and `(0, 2)–(0, 3)`. It has one
  black face `{(0, 0), (0, 2)}` and two white faces, but two black cycles of the corner
  permutation, `{(0, 0)}` and `{(0, 2)}`. Its single-curve state is `{0}`, with `|S| + 1 = 2`, the
  number of black corner cycles.

Orbits are counted with `Equiv.Perm.length_filter_orbitMin`, reading darts as the numbers
`4 v + j`.
-/

namespace MathlibExtTest.FourRegularMapTait

open MetaMathlibExt MetaMathlibExt.FourRegularMap MetaMathlibExt.SetoidSpanningTree Equiv
  Equiv.Perm

/-! ### Counting orbits on dart numbers -/

/-- The number `4 v + j` of the dart `(v, j)`. -/
def code {n : ℕ} (d : Fin n × ZMod 4) : ℕ := 4 * (d.1 : ℕ) + d.2.val

theorem code_injective {n : ℕ} : Function.Injective (code (n := n)) := by
  intro d e h
  unfold code at h
  have h1 := ZMod.val_lt d.2
  have h2 := ZMod.val_lt e.2
  have hv : (d.1 : ℕ) = e.1 := by omega
  have hj : d.2.val = e.2.val := by omega
  exact Prod.ext (Fin.ext hv) (ZMod.val_injective _ hj)

theorem lt_iff_code {n : ℕ} (x : ℕ) : x < 4 * n ↔ ∃ d : Fin n × ZMod 4, code d = x := by
  constructor
  · intro hx
    refine ⟨(⟨x / 4, by omega⟩, ((x % 4 : ℕ) : ZMod 4)), ?_⟩
    unfold code
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 4)]
    change 4 * (x / 4) + x % 4 = x
    omega
  · rintro ⟨d, rfl⟩
    unfold code
    have := ZMod.val_lt d.2
    have := d.1.2
    omega

/-- The permutation `π` read on dart numbers, the identity from `4 n` on. -/
def onCodes {n : ℕ} (π : Perm (Fin n × ZMod 4)) (x : ℕ) : ℕ :=
  if h : x < 4 * n then code (π (⟨x / 4, by omega⟩, ((x % 4 : ℕ) : ZMod 4))) else x

theorem onCodes_code {n : ℕ} (π : Perm (Fin n × ZMod 4)) (d : Fin n × ZMod 4) :
    onCodes π (code d) = code (π d) := by
  have hlt : code d < 4 * n := (lt_iff_code _).2 ⟨d, rfl⟩
  unfold onCodes
  simp only [hlt, ↓reduceDIte]
  congr 2
  apply code_injective
  unfold code
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by norm_num : 4 ∣ 4)]
  change 4 * (code d / 4) + code d % 4 = code d
  omega

/-- The number of cycles of a permutation of darts, as a computable count of least elements. -/
theorem cycleQuotientCount_eq_count {n : ℕ} (π : Perm (Fin n × ZMod 4)) :
    cycleQuotientCount π = ((List.range (4 * n)).filter fun x =>
      (List.range (4 * n)).all fun j => decide (x ≤ (onCodes π)^[j] x)).length :=
  (length_filter_orbitMin π code code_injective (4 * n) lt_iff_code (onCodes π)
    (onCodes_code π)).symm

/-! ### The theta map -/

/-- Edge `j` joins the dart `(0, j)` and the dart `(1, 3 - j)`. -/
def thetaEnd (d : Fin 2 × ZMod 4) : Fin 2 × ZMod 4 := (1 - d.1, 3 - d.2)

theorem thetaEnd_involutive : Function.Involutive thetaEnd := by
  unfold Function.Involutive; decide

/-- The two-vertex map with four parallel edges. -/
def theta : Map (Fin 2) where
  α := thetaEnd_involutive.toPerm
  α_α := thetaEnd_involutive
  α_ne := by decide

/-- The face two-colouring of the theta map with `(0, 0)` black: the darts of even index. -/
def thetaK : theta.Colouring where
  col d := decide (d.2.val % 2 = 0)
  col_α := by decide
  col_rot := by decide

/-- The state `{0}` takes the black dart `(0, 0)` at `0` and the white dart `(1, 1)` at `1`. -/
example : thetaK.stateT {0} = {((0 : Fin 2), (0 : ZMod 4)), (1, 1)} := by decide

/-- The transition involution of a state is an involution. -/
example : ∀ d, thetaK.τ {0} (thetaK.τ {0} d) = d := by decide

/-- The curve permutations of the four states of the theta map have 4, 2, 2 and 4 orbits. -/
example : cycleQuotientCount (thetaK.ρ ∅) = 4 := by rw [cycleQuotientCount_eq_count]; decide

example : cycleQuotientCount (thetaK.ρ {0}) = 2 := by rw [cycleQuotientCount_eq_count]; decide

example : cycleQuotientCount (thetaK.ρ {1}) = 2 := by rw [cycleQuotientCount_eq_count]; decide

example : cycleQuotientCount (thetaK.ρ Finset.univ) = 4 := by
  rw [cycleQuotientCount_eq_count]; decide

/-! ### The figure eight -/

/-- The loops `(0, 0)–(0, 1)` and `(0, 2)–(0, 3)`. -/
def eightEnd (d : Fin 1 × ZMod 4) : Fin 1 × ZMod 4 :=
  (d.1, if d.2.val % 2 = 0 then d.2 + 1 else d.2 - 1)

theorem eightEnd_involutive : Function.Involutive eightEnd := by
  unfold Function.Involutive; decide

/-- The one-vertex map with two loops. -/
def eight : Map (Fin 1) where
  α := eightEnd_involutive.toPerm
  α_α := eightEnd_involutive
  α_ne := by decide

/-- The face two-colouring of the figure eight with `(0, 0)` black. -/
def eightK : eight.Colouring where
  col d := decide (d.2.val % 2 = 0)
  col_α := by decide
  col_rot := by decide

/-- One black face `{(0, 0), (0, 2)}` and two white faces `{(0, 1)}` and `{(0, 3)}`. -/
example : eight.φ (0, 0) = (0, 2) ∧ eight.φ (0, 2) = (0, 0) ∧ eight.φ (0, 1) = (0, 1) ∧
    eight.φ (0, 3) = (0, 3) := by decide

/-- The black darts `(0, 0)` and `(0, 2)` are each fixed by the corner permutation, so they are
two black corner cycles, and the corners are not related across them. -/
example : eight.ψ (0, 0) = (0, 0) ∧ eight.ψ (0, 2) = (0, 2) := by decide

example : eight.corners ((0 : Fin 1), (1 : ZMod 4)) (0, 3) := ⟨1, by rw [zpow_one]; decide⟩

theorem eight_isPlane : eight.IsPlane := by
  unfold Map.IsPlane Map.numFaces
  rw [cycleQuotientCount_eq_count]
  decide

theorem eight_connected : eight.Connected := by
  intro d d'
  have hrot : ∀ k : ℕ, Relation.ReflTransGen (fun a b => b = eight.α a ∨ b = rot a) d
      ((rot ^ k) d) := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      refine ih.tail (Or.inr ?_)
      rw [pow_succ', Perm.mul_apply]
  have h := hrot (d'.2 - d.2).val
  rwa [rot_pow_apply, ZMod.natCast_zmod_val, add_sub_cancel,
    show d.1 = d'.1 from Subsingleton.elim _ _] at h

theorem eight_ρ_empty : cycleQuotientCount (eightK.ρ ∅) = 4 := by
  rw [cycleQuotientCount_eq_count]; decide

theorem eight_ρ_single : cycleQuotientCount (eightK.ρ {0}) = 2 := by
  rw [cycleQuotientCount_eq_count]; decide

/-- The single-curve state `{0}` has `|S| + 1 = 2` black corner cycles, not the one black face. -/
example : eightK.orbB eight.ψ = 2 := by
  have h := ((eightK.cycleQuotientCount_ρ_eq_two_iff eight_connected eight_isPlane {0}).1
    eight_ρ_single).2
  rw [Finset.card_singleton] at h
  omega

/-- The state `{0}` is a spanning tree of the Tait graph, and the empty state is not. -/
example : IsSpanningTree eight.corners eightK.blackLow (fun v => rot (rot (eightK.blackLow v)))
    Finset.univ {0} :=
  (eightK.cycleQuotientCount_ρ_eq_two_iff_isSpanningTree eight_connected eight_isPlane {0}).1
    eight_ρ_single

example : ¬ IsSpanningTree eight.corners eightK.blackLow
    (fun v => rot (rot (eightK.blackLow v))) Finset.univ ∅ := by
  rw [← eightK.cycleQuotientCount_ρ_eq_two_iff_isSpanningTree eight_connected eight_isPlane ∅,
    eight_ρ_empty]
  decide

end MathlibExtTest.FourRegularMapTait
