/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.PvExp

/-! # Signed fixed-point enclosures -/

@[expose] public section

namespace Domains.Biology.ShapeConformationalRatio.Num

open Pv

/- A signed fixed-point interval `[lo, hi] / 2^80`. -/
structure Sv where
  lo : ℤ
  hi : ℤ

/- Membership. -/
def Sv.Mem (x : ℝ) (a : Sv) : Prop := (a.lo : ℝ) / Sc ≤ x ∧ x ≤ (a.hi : ℝ) / Sc

namespace Sv

def ofPv (a : Pv) : Sv := ⟨a.lo, a.hi⟩
def add (a b : Sv) : Sv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def sub (a b : Sv) : Sv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def neg (a : Sv) : Sv := ⟨-a.hi, -a.lo⟩

variable {x y : ℝ} {a b : Sv}

theorem mem_ofPv {a : Pv} (h : Pv.Mem x a) : Sv.Mem x (ofPv a) := by
  unfold Sv.Mem ofPv; push_cast; exact h

theorem mem_add (hx : Sv.Mem x a) (hy : Sv.Mem y b) : Sv.Mem (x + y) (add a b) := by
  unfold Sv.Mem add at *
  push_cast
  constructor
  · rw [add_div]; linarith [hx.1, hy.1]
  · rw [add_div]; linarith [hx.2, hy.2]

theorem mem_sub (hx : Sv.Mem x a) (hy : Sv.Mem y b) : Sv.Mem (x - y) (sub a b) := by
  unfold Sv.Mem sub at *
  push_cast
  constructor
  · rw [sub_div]; linarith [hx.1, hy.2]
  · rw [sub_div]; linarith [hx.2, hy.1]

theorem mem_neg (hx : Sv.Mem x a) : Sv.Mem (-x) (neg a) := by
  unfold Sv.Mem neg at *
  push_cast
  constructor
  · rw [neg_div]; linarith [hx.2]
  · rw [neg_div]; linarith [hx.1]

end Sv

end Domains.Biology.ShapeConformationalRatio.Num
