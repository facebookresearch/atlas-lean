/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import MathlibExt.Order.StrictTotalOrder

/-!
# Ordered fields

An ordered field is a field with a strict total order `<` such that `x < y` implies
`x + z < y + z`, and such that the product of two elements greater than `0` is greater than `0`.
The order is data: a field may carry several such orders, or none.

## Main definitions

* `MathlibExt.OrderedField`: an ordered field structure on a field.
* `MathlibExt.OrderedField.ofLinearOrder`: the strict order of a linear order on a field that is
  compatible with addition and with multiplication by positive elements.
* `MathlibExt.OrderedField.toLinearOrder`: the linear order of an ordered field, in which `x ≤ y`
  means `x = y` or `x < y`.

## Main results

* `MathlibExt.OrderedField.isStrictOrderedRing`: with that linear order, an ordered field is a
  strict ordered ring in Mathlib's sense, so Mathlib's results on linearly ordered fields apply.
* `MathlibExt.OrderedField.toLinearOrder_ofLinearOrder` and
  `MathlibExt.OrderedField.ofLinearOrder_toLinearOrder`: the two constructions are inverse to each
  other.

## References

* [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.1, Definitions 1.1.1
  and 1.1.7, pp. 23–25)][lebl2026basic1]
-/

@[expose] public section

namespace MathlibExt

open MathlibExt.Order

/-- **Ordered field.** Let $F$ be a field. An ordered field structure on $F$ is a binary relation
$<$ on $F$ that is irreflexive (no $x < x$), transitive ($x < y$ and $y < z$ imply $x < z$) and
total on distinct elements (if $x \ne y$, then $x < y$ or $y < x$), such that $x < y$ implies
$x + z < y + z$ for all $x, y, z \in F$, and such that $0 < x$ and $0 < y$ imply $0 < xy$ for all
$x, y \in F$.

Source: [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.1,
Definition 1.1.7, p. 25)][lebl2026basic1], for a field that is an ordered set in the sense of its
Definition 1.1.1 (p. 23): a relation $<$ that is transitive and satisfies trichotomy. -/
@[ext]
structure OrderedField (F : Type*) [Field F] extends StrictTotalOrder F where
  add_lt_add_left : ∀ {x y : F}, lt x y → ∀ z : F, lt (x + z) (y + z)
  mul_pos : ∀ {x y : F}, lt 0 x → lt 0 y → lt 0 (x * y)

namespace OrderedField

variable {F : Type*} [Field F]

/-- **Ordered field of a compatible linear order.** Let $F$ be a field with a linear order $\le$
and its strict order $<$, such that $a \le b$ implies $a + c \le b + c$, and such that $0 < a$
and $b < c$ imply $ab < ac$, for all $a, b, c \in F$. This is the ordered field structure on $F$
given by the relation $<$.

Source: derived here. -/
def ofLinearOrder (F : Type*) [Field F] [LinearOrder F] [IsOrderedAddMonoid F]
    [PosMulStrictMono F] : OrderedField F where
  lt := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  total := lt_or_gt_of_ne
  add_lt_add_left h z := _root_.add_lt_add_left h z
  mul_pos := _root_.mul_pos

/-- **Linear order of an ordered field.** Let $<$ be an ordered field structure on a field $F$.
This is the linear order on $F$ in which $x \le y$ means that $x = y$ or $x < y$, and whose
strict order is $<$.

Source: [J. Lebl, *Basic Analysis I: Introduction to Real Analysis, Volume I* (§1.1,
Definition 1.1.1, p. 23)][lebl2026basic1], which writes $x \le y$ when $x < y$ or $x = y$. -/
@[instance_reducible]
noncomputable def toLinearOrder (O : OrderedField F) : LinearOrder F :=
  haveI := Classical.decRel O.lt
  linearOrderOfSTO O.lt

theorem toLinearOrder_le_iff (O : OrderedField F) (x y : F) :
    (letI := O.toLinearOrder; x ≤ y) ↔ x = y ∨ O.lt x y :=
  Iff.rfl

theorem toLinearOrder_lt_iff (O : OrderedField F) (x y : F) :
    (letI := O.toLinearOrder; x < y) ↔ O.lt x y :=
  Iff.rfl

/-- **An ordered field is a strict ordered ring.** Let $<$ be an ordered field structure on a
field $F$, and let $x \le y$ mean that $x = y$ or $x < y$. Then, for all $a, b, c \in F$:
$a \le b$ implies $a + c \le b + c$ and $c + a \le c + b$; $a + b \le a + c$ implies $b \le c$,
and $b + a \le c + a$ implies $b \le c$; $0 < a$ and $b < c$ imply $ab < ac$ and $ba < ca$.
Moreover $0 \le 1$, and $F$ has two distinct elements.

Source: derived here. -/
theorem isStrictOrderedRing (O : OrderedField F) :
    letI := O.toLinearOrder
    IsStrictOrderedRing F := by
  let := O.toLinearOrder
  have : IsOrderedAddMonoid F :=
    { add_le_add_left := fun a b hab c => by
        rcases hab with rfl | hab
        · exact le_rfl
        · exact Or.inr (O.add_lt_add_left hab c) }
  have : ZeroLEOneClass F := by
    refine ⟨Or.inr ?_⟩
    rcases O.total (zero_ne_one (α := F)) with h | h
    · exact h
    · have hneg : O.lt 0 (-1) := by simpa using O.add_lt_add_left h (-1)
      have hone : O.lt 0 1 := by simpa using O.mul_pos hneg hneg
      exact (O.irrefl 0 (O.trans hone h)).elim
  exact IsStrictOrderedRing.of_mul_pos fun _ _ => O.mul_pos

theorem toLinearOrder_ofLinearOrder (F : Type*) [Field F] [LinearOrder F]
    [IsOrderedAddMonoid F] [PosMulStrictMono F] :
    (ofLinearOrder F).toLinearOrder = ‹LinearOrder F› :=
  LinearOrder.ext_lt fun _ _ => Iff.rfl

theorem ofLinearOrder_toLinearOrder (O : OrderedField F) :
    letI := O.toLinearOrder
    haveI := O.isStrictOrderedRing
    ofLinearOrder F = O := by
  ext
  rfl

end OrderedField

end MathlibExt
