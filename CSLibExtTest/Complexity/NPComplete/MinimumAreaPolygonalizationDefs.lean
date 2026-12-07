/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumAreaPolygonalizationDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.QuadraticProgramming (RatCode ratVal)
open MathlibExt.Geometry.SegmentVisibilityShared (IsSimplePolygon edge)

private theorem accepts_encoding (i : MinimumAreaPolygonalizationInstance) :
    minimumAreaPolygonalizationDec (bitEncode i) = true ↔
      WellFormed i ∧ MinimumAreaPolygonalizationFeasible i := by
  simp [minimumAreaPolygonalizationDec, bitDecode_bitEncode]

/-- A polygon whose three vertices are `(0, 0), (1, 0), (0, 1)`, in this order, is simple. -/
private theorem isSimplePolygon_rightTriangle (v : Fin 3 → ℝ × ℝ) (h0 : v 0 = (0, 0))
    (h1 : v 1 = (1, 0)) (h2 : v 2 = (0, 1)) : IsSimplePolygon v := by
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have hcons : ∀ i, edge v i ∩ edge v (finRotate 3 i) = {v (finRotate 3 i)} := by
    intro i
    rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      simp only [edge, r0, r1, r2, h0, h1, h2] <;>
      ext p <;>
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff] <;>
      constructor <;>
      first
        | (rintro rfl; exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
        | (rintro ⟨⟨a, b, -, -, hab, rfl⟩, ⟨c, d, -, -, hcd, h⟩⟩
           have hx := congrArg Prod.fst h
           have hy := congrArg Prod.snd h
           simp at hx hy
           ext <;> simp <;> linarith)
  refine ⟨le_rfl, fun i => ?_, fun i j hij => ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩⟩
  · rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) i with rfl | rfl | rfl <;>
      simp [r0, r1, r2, h0, h1, h2]
  · subst h
    exact hcons i
  · subst h
    rw [Set.inter_comm]
    exact hcons j
  · exact absurd ((by decide : ∀ i j : Fin 3, i ≠ j → j ≠ finRotate 3 i → i = finRotate 3 j)
      i j hij h) h'

/-- The right triangle `(0, 0), (1, 0), (0, 1)`, of area `1/2`, with the area bound `A`. -/
private abbrev triangle (A : RatCode) : MinimumAreaPolygonalizationInstance :=
  ([((0, 0), (0, 0)), ((1, 0), (0, 0)), ((0, 0), (1, 0))], A)

/-- The triangle's listed points, in the real plane. -/
private theorem point_triangle (A : RatCode) :
    point (triangle A) (0 : Fin 3) = (0, 0) ∧ point (triangle A) (1 : Fin 3) = (1, 0) ∧
      point (triangle A) (2 : Fin 3) = (0, 1) := by
  have c0 : coord (triangle A) (0 : Fin 3) = (0, 0) := rfl
  have c1 : coord (triangle A) (1 : Fin 3) = (1, 0) := rfl
  have c2 : coord (triangle A) (2 : Fin 3) = (0, 1) := rfl
  simp [point, c0, c1, c2]

/-- The cross term `x_a y_b - x_b y_a` of the triangle's listed points `a` and `b`. -/
private def cross (a b : Fin 3) : ℤ :=
  (coord (triangle ((0, 0), 1)) a).1 * (coord (triangle ((0, 0), 1)) b).2 -
    (coord (triangle ((0, 0), 1)) b).1 * (coord (triangle ((0, 0), 1)) a).2

/-- Every cyclic order of the triangle's vertices has twice its signed area equal to `±1`. -/
private theorem abs_twiceSignedArea_triangle (A : RatCode) (σ : Equiv.Perm (Fin 3)) :
    |twiceSignedArea (triangle A) σ| = 1 := by
  have h : twiceSignedArea (triangle A) σ = ∑ j : Fin 3, cross (σ j) (σ (finRotate 3 j)) := rfl
  rw [h, Fin.sum_univ_three, show finRotate 3 0 = 1 by decide, show finRotate 3 1 = 2 by decide,
    show finRotate 3 2 = 0 by decide]
  exact (by decide : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      |cross a b + cross b c + cross c a| = 1) _ _ _ (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))

/-- The triangle in its listed order, as a simple polygon. -/
private theorem isSimplePolygon_triangle (A : RatCode) :
    IsSimplePolygon (point (triangle A) ∘ (1 : Equiv.Perm (Fin 3))) :=
  isSimplePolygon_rightTriangle _ (point_triangle A).1 (point_triangle A).2.1
    (point_triangle A).2.2

/-- The triangle is well formed for every bound with a positive denominator. -/
private theorem wellFormed_triangle {A : RatCode} (hA : 0 < A.2) : WellFormed (triangle A) :=
  ⟨(by decide : Function.Injective (coord (triangle ((0, 0), 1)))), hA⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : minimumAreaPolygonalizationDec [true] = false := by
  have h : bitDecode (α := MinimumAreaPolygonalizationInstance) [true] = none := rfl
  simp [minimumAreaPolygonalizationDec, h]

/-- At `A = 1/2` the triangle is a yes-instance: its listed order has area `1/2`. -/
example : minimumAreaPolygonalizationDec (bitEncode (triangle ((1, 0), 2))) = true := by
  refine (accepts_encoding _).2 ⟨wellFormed_triangle (by decide), 1, isSimplePolygon_triangle _, ?_⟩
  rw [← Int.cast_abs, abs_twiceSignedArea_triangle]
  norm_num [ratVal]

/-- At `A = 1` the triangle is a yes-instance as well. -/
example : minimumAreaPolygonalizationDec (bitEncode (triangle ((1, 0), 1))) = true := by
  refine (accepts_encoding _).2 ⟨wellFormed_triangle (by decide), 1, isSimplePolygon_triangle _, ?_⟩
  rw [← Int.cast_abs, abs_twiceSignedArea_triangle]
  norm_num [ratVal]

/-- At `A = 0` the triangle is a well-formed no-instance: every cyclic order of its vertices has
area `1/2`. -/
example : WellFormed (triangle ((0, 0), 1)) ∧
    minimumAreaPolygonalizationDec (bitEncode (triangle ((0, 0), 1))) = false := by
  refine ⟨wellFormed_triangle (by decide), ?_⟩
  rw [Bool.eq_false_iff]
  intro hacc
  obtain ⟨-, σ, -, harea⟩ := (accepts_encoding _).1 hacc
  rw [← Int.cast_abs, abs_twiceSignedArea_triangle] at harea
  norm_num [ratVal] at harea

/-- A single point with area bound one decodes to a well-formed instance, but cannot form a
simple polygon. -/
example :
    let i : MinimumAreaPolygonalizationInstance := ([((0, 0), (0, 0))], ((1, 0), 1))
    bitDecode (bitEncode i) = some i ∧ WellFormed i ∧
      minimumAreaPolygonalizationDec (bitEncode i) = false := by
  dsimp only
  refine ⟨bitDecode_bitEncode _, ⟨?_, by decide⟩, ?_⟩
  · intro a b _
    apply Fin.ext
    have ha : a.val < 1 := a.isLt
    have hb : b.val < 1 := b.isLt
    omega
  · cases h : minimumAreaPolygonalizationDec
        (bitEncode (([((0, 0), (0, 0))], ((1, 0), 1)) : MinimumAreaPolygonalizationInstance)) with
    | false => rfl
    | true =>
      obtain ⟨_, _, hSimple, _⟩ := (accepts_encoding _).1 h
      exact ((by decide : ¬ (3 : Nat) ≤ 1) hSimple.1).elim

/-- A zero denominator is malformed even though the instance has a valid bitstring encoding. -/
example : minimumAreaPolygonalizationDec
    (bitEncode (([((0, 0), (0, 0))], ((1, 0), 0)) : MinimumAreaPolygonalizationInstance)) =
      false := by
  have h : ¬ WellFormed (([((0, 0), (0, 0))], ((1, 0), 0)) :
      MinimumAreaPolygonalizationInstance) := fun h => (by decide : ¬ 0 < (0 : Nat)) h.2
  simp [minimumAreaPolygonalizationDec, bitDecode_bitEncode, h]

end MetaMathlibExt.Complexity.NPComplete.MinimumAreaPolygonalization
