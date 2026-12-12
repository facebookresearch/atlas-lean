/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

/-!
# Signed cellular cochains for a Moore-space product

The two even sphere cells are `a` and `b`. The degree-two attachment has `db = 2u`.
Only the coefficient of the mixed cup into the top cell varies. In the Moore factor
`dc = 2v`; the odd coordinate `v` changes sign when moved past another odd cell.
-/

@[expose] public section

namespace MooreCup

inductive XCell | pt | a | b | u | top deriving DecidableEq, Repr
inductive YCell | pt | c | v deriving DecidableEq, Repr

namespace XCell

def deg : XCell → ℕ | .pt => 0 | .a | .b => 2 | .u => 3 | .top => 4
end XCell

namespace YCell

def deg : YCell → ℕ | .pt => 0 | .c => 2 | .v => 3
end YCell

variable {R : Type*} [CommRing R]

abbrev V (R : Type*) := XCell → R

def baseOne : V R | .pt => 1 | _ => 0

def baseCup (k : R) (x y : V R) : V R
  | .pt => x .pt * y .pt
  | .a => x .pt * y .a + x .a * y .pt
  | .b => x .pt * y .b + x .b * y .pt
  | .u => x .pt * y .u + x .u * y .pt
  | .top => x .pt * y .top + x .top * y .pt + k * (x .a * y .b + x .b * y .a)

def baseD (x : V R) : V R | .u => 2 * x .b | _ => 0

def parity (x : V R) : V R | .u => -x .u | i => x i

-- This tag keeps the multiplication with incidence k distinct from pointwise multiplication.
@[implicit_reducible] def Co (_k : R) := YCell → V R

instance instAddCommGroupCo (k : R) : AddCommGroup (Co k) :=
  inferInstanceAs (AddCommGroup (YCell → V R))

variable {k : R}

def unit : Co k | .pt => baseOne | _ => 0

/-- **The signed cellular cup product for the two attachments.** Let the two sphere cells
have degree two, with mixed cup coefficient $k$ on the four-cell, and let the Moore factor
have cells in degrees zero, two and three. Multiplication of product cochains uses the
factor cups; an odd Moore cell changes sign when it crosses an odd cochain of the first
factor. The four-cell coefficient distinguishes the product attachment ($k=1$) from the
wedge attachment ($k=0$).

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the two cell models
and the mixed cup. The signed integral cochain formula is derived here. -/
def cup (x y : Co k) : Co k
  | .pt => baseCup k (x .pt) (y .pt)
  | .c => baseCup k (x .pt) (y .c) + baseCup k (x .c) (y .pt)
  | .v => baseCup k (x .pt) (y .v) + baseCup k (x .v) (parity (y .pt))

def sign (x : Co k) : Co k | .pt => parity (x .pt) | .c => parity (x .c) | .v => -parity (x .v)

def differential (x : Co k) : Co k
  | .pt => baseD (x .pt)
  | .c => baseD (x .c)
  | .v => baseD (x .v) + parity (x .c) + parity (x .c)

lemma add_entry (x y : Co k) (j i) : (x+y) j i = x j i + y j i := rfl
lemma zero_entry (j i) : (0 : Co k) j i = 0 := rfl
lemma neg_entry (x : Co k) (j i) : (-x) j i = -(x j i) := rfl

local macro "cell_calc" : tactic => `(tactic|
  (funext j i; cases j <;> cases i <;>
    simp only [cup, unit, baseOne, baseCup, baseD, parity, sign, differential,
      add_entry, zero_entry, neg_entry, Pi.zero_apply, Pi.add_apply, Pi.neg_apply] <;> ring))

instance instRingCo : Ring (Co k) where
  __ := (inferInstance : AddCommGroup (Co k))
  one := unit
  mul := cup
  one_mul x := by change cup unit x = x; cell_calc
  mul_one x := by change cup x unit = x; cell_calc
  mul_assoc x y z := by change cup (cup x y) z = cup x (cup y z); cell_calc
  left_distrib x y z := by change cup x (y + z) = cup x y + cup x z; cell_calc
  right_distrib x y z := by change cup (x + y) z = cup x z + cup y z; cell_calc
  zero_mul x := by change cup 0 x = 0; cell_calc
  mul_zero x := by change cup x 0 = 0; cell_calc
  natCast n := n • unit
  natCast_zero := by simp
  natCast_succ n := by change (n+1) • unit = n • unit + (unit : Co k); rw [add_smul, one_smul]
  intCast z := z • unit
  intCast_ofNat n := by exact natCast_zsmul ..
  intCast_negSucc n := by change Int.negSucc n • unit = -((n+1) • (unit : Co k)); simp

lemma d_zero : differential (0 : Co k) = 0 := by cell_calc
lemma d_add (x y : Co k) : differential (x+y) = differential x + differential y := by cell_calc

def d : Co k →+ Co k where
  toFun := differential
  map_zero' := d_zero
  map_add' := d_add

lemma d_one : d (1 : Co k) = 0 := by change differential unit = _; cell_calc

/-- **The Moore-product cellular coboundary squares to zero and is a signed derivation.**
For the integral degree-two attachments and mixed four-cell cup coefficient $k$, the
cellular product differential satisfies $d^2=0$ and $d(xy)=(dx)y+(-1)^{|x|}x(dy)$, where
the sign operator acts separately on the homogeneous components of an arbitrary cochain.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.6, printed pp. 307–308, for the cellular
attachments and product formula. The cochain identities over a commutative ring are derived here. -/
theorem d_laws (x y : Co k) : d (d x) = 0 ∧ d (x*y) = d x * y + sign x * d y := by
  constructor
  · change differential (differential x) = _; cell_calc
  · change differential (cup x y) = cup (differential x) y + cup (sign x) (differential y)
    cell_calc

lemma d_sign (x : Co k) : d (sign x) = - sign (d x) := by
  change differential (sign x) = -sign (differential x); cell_calc

end MooreCup
