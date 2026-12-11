/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # A nonzero ternary congruence solution in a closed box -/

namespace MetaMathlibExt

private lemma bound {e : ℝ} (he : 0 ≤ e) (i j : Fin (⌊e⌋₊ + 1)) :
    |((i.val : ℤ) - j.val : ℤ)| ≤ e := by
  have h₁ : (i.val : ℝ) ≤ (⌊e⌋₊ : ℕ) := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have h₂ : (j.val : ℝ) ≤ (⌊e⌋₊ : ℕ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  push_cast; rw [abs_le]; have := Nat.floor_le he
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i.val,Nat.cast_nonneg (α := ℝ) j.val]

/-- **A box of sufficient size contains a nonzero solution of a ternary linear congruence.**
Let $m$ be a positive integer and $a,b,c$ integer coefficients. If three positive real bounds
$u,v,w$ satisfy $uvw\ge m$, some nonzero integer triple $(x,y,z)$ satisfies
$ax+by+cz\equiv0\pmod m$ and $|x|\le u$, $|y|\le v$, $|z|\le w$.

Source: P. L. Clark, [*Quadratic Forms over Global Fields*](https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf),
§2.4, Lemma 13, p. 7. Its proof is assigned as an exercise and derived here. -/
public theorem ternary_congruence_real_box_witness (m : ℕ) (hm : 0 < m) (a b c : ℤ)
    (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (h : m ≤ u * v * w) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ (m : ℤ) ∣ a*x+b*y+c*z ∧
      |(x : ℝ)| ≤ u ∧ |(y : ℝ)| ≤ v ∧ |(z : ℝ)| ≤ w := by
  let : NeZero m := ⟨hm.ne'⟩
  let T := Fin (⌊u⌋₊+1) × Fin (⌊v⌋₊+1) × Fin (⌊w⌋₊+1)
  let f (s : T) : ZMod m := a*s.1.val + b*s.2.1.val + c*s.2.2.val
  have lt : (m : ℝ) < (⌊u⌋₊+1 : ℝ)*((⌊v⌋₊+1)*(⌊w⌋₊+1)) := by
    refine h.trans_lt ?_; rw [mul_assoc]; gcongr <;> apply Nat.lt_floor_add_one
  obtain ⟨i,j,ne,E⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [T,Fintype.card_prod,Fintype.card_fin,ZMod.card]; exact_mod_cast lt)
  refine ⟨(i.1.val:ℤ)-j.1.val,(i.2.1.val:ℤ)-j.2.1.val,(i.2.2.val:ℤ)-j.2.2.val,?_,?_,?_,?_,?_⟩
  · by_contra! H; apply ne; rcases H with ⟨h₁,h₂,h₃⟩
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp; push_cast; dsimp [f] at E
    linear_combination E
  · simpa using bound hu.le i.1 j.1
  · simpa using bound hv.le i.2.1 j.2.1
  · simpa using bound hw.le i.2.2 j.2.2

end MetaMathlibExt
