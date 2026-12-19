/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic

/-!
# The eight central extension classes of the Klein four group

## References

* J. S. Milne, *Class Field Theory*, II, Example 1.18(b).
-/
namespace groupCohomology
private abbrev B :=
  ZMod 2

private abbrev G :=
  Multiplicative (B × B)

private abbrev T :=
  B × B × B

private noncomputable abbrev R :=
  Rep.trivial B G B

private abbrev v (i j : B) : G :=
  Multiplicative.ofAdd (i, j)

private lemma bitNeg (a : B) : -a = a := by revert a; decide +kernel

private lemma bitTwo : (2 : B) = 0 := by decide

private def form (t : T) (p : G × G) : B :=
  t.1 * p.1.toAdd.1 * p.2.toAdd.1 + t.2.1 * p.1.toAdd.2 * p.2.toAdd.2 +
    t.2.2 * p.1.toAdd.2 * p.2.toAdd.1

private lemma form_ok (t : T) : form t ∈ cocycles₂ R := by
  apply (mem_cocycles₂_iff _).mpr; rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
  change _ + _ = form t _ + form t _
  change
    t.1 * (a + c) * e + t.2.1 * (b + d) * f + t.2.2 * (b + d) * e +
        (t.1 * a * c + t.2.1 * b * d + t.2.2 * b * c) =
      (t.1 * c * e + t.2.1 * d * f + t.2.2 * d * e) +
        (t.1 * a * (c + e) + t.2.1 * b * (d + f) + t.2.2 * b * (c + e))
  ring

private noncomputable def cls (t : T) :=
  H2π R ⟨form t, form_ok t⟩

private def extract (f : G × G → B) : T :=
  (f (v 1 0, v 1 0) - f (1, 1), f (v 0 1, v 0 1) - f (1, 1),
    f (v 0 1, v 1 0) - f (v 1 0, v 0 1))

private lemma inject : Function.Injective cls := by
  intro s t h; obtain ⟨b, hb⟩ := (H2π_eq_iff _ _).mp h
  have e (x y : G) : b y - b (x * y) + b x = form s (x, y) - form t (x, y) :=
    congrFun hb (x, y)
  obtain ⟨s₁, s₂, s₃⟩ := s; obtain ⟨t₁, t₂, t₃⟩ := t
  have z : b 1 - b 1 + b 1 = 0 := by simpa [form] using e 1 1
  have a := e (v 1 0) (v 1 0); have c := e (v 0 1) (v 0 1); have d := e (v 0 1) (v 1 0)
  have d' := e (v 1 0) (v 0 1)
  change b (v 1 0) - b 1 + b (v 1 0) = _ at a; change b (v 0 1) - b 1 + b (v 0 1) = _ at c
  have sw : v 0 1 * v 1 0 = v 1 0 * v 0 1 := mul_comm ..; rw [sw] at d
  simp [form, v] at a c d d'; apply Prod.ext
  · linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        | (ring_nf; simp only [show (2 : B) = 0 by decide, mul_zero])))
      -a - z
  apply Prod.ext
  · linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        | (ring_nf; simp only [show (2 : B) = 0 by decide, mul_zero])))
      -c - z
  linear_combination d' - d

private def adj (f : G × G → B) (x : G) : B :=
  if x = 1 then f (1, 1) else if x = v 1 1 then f (v 1 0, v 0 1) else 0

private lemma casesG (x : G) : x = 1 ∨ x = v 1 0 ∨ x = v 0 1 ∨ x = v 1 1 := by
  revert x
  decide +kernel

private lemma surj : Function.Surjective cls := by
  intro X
  induction X using H2_induction_on with
  | h f => ?_
  have C (i j k : G) : f (i * j, k) + f (i, j) = f (j, k) + f (i, j * k) :=
    (mem_cocycles₂_iff _).mp f.2 i j k
  refine ⟨extract f, Eq.symm ((H2π_eq_iff _ _).mpr ⟨adj f, ?_⟩)⟩
  funext p; rcases p with ⟨x, y⟩
  change adj f y - adj f (x * y) + adj f x = f (x, y) - form (extract f) (x, y)
  rcases casesG x with rfl | rfl | rfl | rfl <;>
    rcases casesG y with rfl | rfl | rfl | rfl
  · change f (1, 1) - f (1, 1) + f (1, 1) = f (1, 1) - form (extract f) (1, 1)
    change
      f (1, 1) - f (1, 1) + f (1, 1) =
        f (1, 1) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 0 * 0 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 0 * 0 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 0 * 0)
    ring
  · change 0 - 0 + f (1, 1) = f (1, (v 1 0)) - form (extract f) (1, (v 1 0))
    change
      0 - 0 + f (1, 1) =
        f (1, (v 1 0)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 0 * 1 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 0 * 0 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 0 * 1)
    have h1 : f (1, (v 1 0)) + f (1, 1) = f (1, (v 1 0)) + f (1, (v 1 0)) := C 1 1 (v 1 0)
    linear_combination h1
  · change 0 - 0 + f (1, 1) = f (1, (v 0 1)) - form (extract f) (1, (v 0 1))
    change
      0 - 0 + f (1, 1) =
        f (1, (v 0 1)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 0 * 0 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 0 * 1 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 0 * 0)
    have h2 : f (1, (v 0 1)) + f (1, 1) = f (1, (v 0 1)) + f (1, (v 0 1)) := C 1 1 (v 0 1)
    linear_combination h2
  · change
      f ((v 1 0), (v 0 1)) - f ((v 1 0), (v 0 1)) + f (1, 1) =
        f (1, (v 1 1)) - form (extract f) (1, (v 1 1))
    change
      f ((v 1 0), (v 0 1)) - f ((v 1 0), (v 0 1)) + f (1, 1) =
        f (1, (v 1 1)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 0 * 1 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 0 * 1 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 0 * 1)
    have h3 : f (1, (v 1 1)) + f (1, 1) = f (1, (v 1 1)) + f (1, (v 1 1)) := C 1 1 (v 1 1)
    linear_combination h3
  · change f (1, 1) - 0 + 0 = f ((v 1 0), 1) - form (extract f) ((v 1 0), 1)
    change
      f (1, 1) - 0 + 0 =
        f ((v 1 0), 1) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 1 * 0 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 0 * 0 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 0 * 0)
    have h16 : f ((v 1 0), 1) + f ((v 1 0), 1) = f (1, 1) + f ((v 1 0), 1) :=
      C (v 1 0) 1 1
    linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        | (ring_nf; simp only [show (2 : B) = 0 by decide, mul_zero, sub_self])))
      h16
  · change 0 - f (1, 1) + 0 = f ((v 1 0), (v 1 0)) - form (extract f) ((v 1 0), (v 1 0))
    change
      0 - f (1, 1) + 0 =
        f ((v 1 0), (v 1 0)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 1 * 1 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 0 * 0 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 0 * 1)
    (first
      |
        (solve
          | ring)
      | (ring_nf; simp only [bitNeg]))
  · change
      0 - f ((v 1 0), (v 0 1)) + 0 =
        f ((v 1 0), (v 0 1)) - form (extract f) ((v 1 0), (v 0 1))
    change
      0 - f ((v 1 0), (v 0 1)) + 0 =
        f ((v 1 0), (v 0 1)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 1 * 0 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 0 * 1 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 0 * 0)
    (first
      |
        (solve
          | ring)
      | (ring_nf; simp only [bitNeg]))
  · change
      f ((v 1 0), (v 0 1)) - 0 + 0 =
        f ((v 1 0), (v 1 1)) - form (extract f) ((v 1 0), (v 1 1))
    change
      f ((v 1 0), (v 0 1)) - 0 + 0 =
        f ((v 1 0), (v 1 1)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 1 * 1 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 0 * 1 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 0 * 1)
    have h2 : f (1, (v 0 1)) + f (1, 1) = f (1, (v 0 1)) + f (1, (v 0 1)) := C 1 1 (v 0 1)
    have h22 :
      f (1, (v 0 1)) + f ((v 1 0), (v 1 0)) =
        f ((v 1 0), (v 0 1)) + f ((v 1 0), (v 1 1)) :=
      C (v 1 0) (v 1 0) (v 0 1)
    linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        | (ring_nf; simp only [show (2 : B) = 0 by decide, mul_zero, sub_self])))
      h2 + h22
  · change f (1, 1) - 0 + 0 = f ((v 0 1), 1) - form (extract f) ((v 0 1), 1)
    change
      f (1, 1) - 0 + 0 =
        f ((v 0 1), 1) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 0 * 0 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 1 * 0 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 1 * 0)
    have h32 : f ((v 0 1), 1) + f ((v 0 1), 1) = f (1, 1) + f ((v 0 1), 1) :=
      C (v 0 1) 1 1
    linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        | (ring_nf; simp only [show (2 : B) = 0 by decide, mul_zero, sub_self])))
      h32
  · change
      0 - f ((v 1 0), (v 0 1)) + 0 =
        f ((v 0 1), (v 1 0)) - form (extract f) ((v 0 1), (v 1 0))
    change
      0 - f ((v 1 0), (v 0 1)) + 0 =
        f ((v 0 1), (v 1 0)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 0 * 1 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 1 * 0 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 1 * 1)
    (first
      |
        (solve
          | ring)
      | (ring_nf; simp only [bitNeg]))
  · change 0 - f (1, 1) + 0 = f ((v 0 1), (v 0 1)) - form (extract f) ((v 0 1), (v 0 1))
    change
      0 - f (1, 1) + 0 =
        f ((v 0 1), (v 0 1)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 0 * 0 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 1 * 1 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 1 * 0)
    (first
      |
        (solve
          | ring)
      | (ring_nf; simp only [bitNeg]))
  · change
      f ((v 1 0), (v 0 1)) - 0 + 0 =
        f ((v 0 1), (v 1 1)) - form (extract f) ((v 0 1), (v 1 1))
    change
      f ((v 1 0), (v 0 1)) - 0 + 0 =
        f ((v 0 1), (v 1 1)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 0 * 1 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 1 * 1 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 1 * 1)
    have h16 : f ((v 1 0), 1) + f ((v 1 0), 1) = f (1, 1) + f ((v 1 0), 1) :=
      C (v 1 0) 1 1
    have h26 :
      f ((v 1 1), (v 0 1)) + f ((v 1 0), (v 0 1)) =
        f ((v 0 1), (v 0 1)) + f ((v 1 0), 1) :=
      C (v 1 0) (v 0 1) (v 0 1)
    have h38 :
      f ((v 1 1), (v 0 1)) + f ((v 0 1), (v 1 0)) =
        f ((v 1 0), (v 0 1)) + f ((v 0 1), (v 1 1)) :=
      C (v 0 1) (v 1 0) (v 0 1)
    linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        | (ring_nf; simp only [show (2 : B) = 0 by decide, mul_zero, sub_self])))
      h16 + h26 + h38
  · change
      f (1, 1) - f ((v 1 0), (v 0 1)) + f ((v 1 0), (v 0 1)) =
        f ((v 1 1), 1) - form (extract f) ((v 1 1), 1)
    change
      f (1, 1) - f ((v 1 0), (v 0 1)) + f ((v 1 0), (v 0 1)) =
        f ((v 1 1), 1) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 1 * 0 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 1 * 0 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 1 * 0)
    have h24 :
      f ((v 1 1), 1) + f ((v 1 0), (v 0 1)) = f ((v 0 1), 1) + f ((v 1 0), (v 0 1)) :=
      C (v 1 0) (v 0 1) 1
    have h32 : f ((v 0 1), 1) + f ((v 0 1), 1) = f (1, 1) + f ((v 0 1), 1) :=
      C (v 0 1) 1 1
    linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        | (ring_nf; simp only [show (2 : B) = 0 by decide, mul_zero, sub_self])))
      h24 + h32
  · change
      0 - 0 + f ((v 1 0), (v 0 1)) =
        f ((v 1 1), (v 1 0)) - form (extract f) ((v 1 1), (v 1 0))
    change
      0 - 0 + f ((v 1 0), (v 0 1)) =
        f ((v 1 1), (v 1 0)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 1 * 1 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 1 * 0 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 1 * 1)
    have h2 : f (1, (v 0 1)) + f (1, 1) = f (1, (v 0 1)) + f (1, (v 0 1)) := C 1 1 (v 0 1)
    have h22 :
      f (1, (v 0 1)) + f ((v 1 0), (v 1 0)) =
        f ((v 1 0), (v 0 1)) + f ((v 1 0), (v 1 1)) :=
      C (v 1 0) (v 1 0) (v 0 1)
    have h25 :
      f ((v 1 1), (v 1 0)) + f ((v 1 0), (v 0 1)) =
        f ((v 0 1), (v 1 0)) + f ((v 1 0), (v 1 1)) :=
      C (v 1 0) (v 0 1) (v 1 0)
    linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        |
          (ring_nf;
            simp only [show (2 : B) = 0 by decide, mul_zero, add_zero, sub_self])))
      h2 + h22 + h25
  · change
      0 - 0 + f ((v 1 0), (v 0 1)) =
        f ((v 1 1), (v 0 1)) - form (extract f) ((v 1 1), (v 0 1))
    change
      0 - 0 + f ((v 1 0), (v 0 1)) =
        f ((v 1 1), (v 0 1)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 1 * 0 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 1 * 1 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 1 * 0)
    have h16 : f ((v 1 0), 1) + f ((v 1 0), 1) = f (1, 1) + f ((v 1 0), 1) :=
      C (v 1 0) 1 1
    have h26 :
      f ((v 1 1), (v 0 1)) + f ((v 1 0), (v 0 1)) =
        f ((v 0 1), (v 0 1)) + f ((v 1 0), 1) :=
      C (v 1 0) (v 0 1) (v 0 1)
    linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        | (ring_nf; simp only [show (2 : B) = 0 by decide, mul_zero, sub_self])))
      h16 + h26
  · change
      f ((v 1 0), (v 0 1)) - f (1, 1) + f ((v 1 0), (v 0 1)) =
        f ((v 1 1), (v 1 1)) - form (extract f) ((v 1 1), (v 1 1))
    change
      f ((v 1 0), (v 0 1)) - f (1, 1) + f ((v 1 0), (v 0 1)) =
        f ((v 1 1), (v 1 1)) -
          ((f ((v 1 0), (v 1 0)) - f (1, 1)) * 1 * 1 +
              (f ((v 0 1), (v 0 1)) - f (1, 1)) * 1 * 1 +
            (f ((v 0 1), (v 1 0)) - f ((v 1 0), (v 0 1))) * 1 * 1)
    have h16 : f ((v 1 0), 1) + f ((v 1 0), 1) = f (1, 1) + f ((v 1 0), 1) :=
      C (v 1 0) 1 1
    have h26 :
      f ((v 1 1), (v 0 1)) + f ((v 1 0), (v 0 1)) =
        f ((v 0 1), (v 0 1)) + f ((v 1 0), 1) :=
      C (v 1 0) (v 0 1) (v 0 1)
    have h27 :
      f ((v 1 1), (v 1 1)) + f ((v 1 0), (v 0 1)) =
        f ((v 0 1), (v 1 1)) + f ((v 1 0), (v 1 0)) :=
      C (v 1 0) (v 0 1) (v 1 1)
    have h38 :
      f ((v 1 1), (v 0 1)) + f ((v 0 1), (v 1 0)) =
        f ((v 1 0), (v 0 1)) + f ((v 0 1), (v 1 1)) :=
      C (v 0 1) (v 1 0) (v 0 1)
    linear_combination (norm :=
      (first
        |
          (solve
            | ring)
        |
          (ring_nf;
            simp only [show (2 : B) = 0 by decide, mul_zero, add_zero, sub_self,
              neg_zero])))
      h16 + h26 + h27 + h38

private def middle (t : T) (x y : T) : T :=
  (x.1 + y.1 + form t (v x.2.1 x.2.2, v y.2.1 y.2.2), x.2.1 + y.2.1, x.2.2 + y.2.2)

private def hasModel {H : Type*} [Group H] (t : T) :=
  ∃ e : T ≃ H, ∀ x y, e (middle t x y) = e x * e y

private def liftWord {H : Type*} [Group H] (z x y : H) (p : T) :=
  z ^ p.1.val * x ^ p.2.1.val * y ^ p.2.2.val

private lemma table {H : Type*} [Group H] (t : T) (z x y : H)
    (bi : Function.Bijective (liftWord z x y))
    (law : ∀ a b, liftWord z x y (middle t a b) = liftWord z x y a * liftWord z x y b) :
    hasModel (H := H) t :=
  ⟨Equiv.ofBijective _ bi, law⟩

private abbrev E :=
  Multiplicative (B × B × B)

private abbrev C :=
  Multiplicative (ZMod 4 × B)

private abbrev D :=
  DihedralGroup 4

private abbrev Q :=
  QuaternionGroup 2

private lemma type000 : hasModel (H := E) (0, 0, 0) := by
  apply
    table _ (Multiplicative.ofAdd (1, 0, 0) : E) (Multiplicative.ofAdd (0, 1, 0) : E)
      (Multiplicative.ofAdd (0, 0, 1) : E)
  · constructor <;> decide +kernel
  · decide +kernel

private lemma type001 : hasModel (H := D) (0, 0, 1) := by
  apply table _ (.r 2 : D) (.sr 0 : D) (.sr 1 : D)
  · constructor <;> decide +kernel
  · decide +kernel

private lemma type010 : hasModel (H := C) (0, 1, 0) := by
  apply
    table _ (Multiplicative.ofAdd (2, 0) : C) (Multiplicative.ofAdd (0, 1) : C)
      (Multiplicative.ofAdd (1, 0) : C)
  · constructor <;> decide +kernel
  · decide +kernel

private lemma type011 : hasModel (H := D) (0, 1, 1) := by
  apply table _ (.r 2 : D) (.sr 0 : D) (.r 1 : D)
  · constructor <;> decide +kernel
  · decide +kernel

private lemma type100 : hasModel (H := C) (1, 0, 0) := by
  apply
    table _ (Multiplicative.ofAdd (2, 0) : C) (Multiplicative.ofAdd (1, 0) : C)
      (Multiplicative.ofAdd (0, 1) : C)
  · constructor <;> decide +kernel
  · decide +kernel

private lemma type101 : hasModel (H := D) (1, 0, 1) := by
  apply table _ (.r 2 : D) (.r 1 : D) (.sr 1 : D)
  · constructor <;> decide +kernel
  · decide +kernel

private lemma type110 : hasModel (H := C) (1, 1, 0) := by
  apply
    table _ (Multiplicative.ofAdd (2, 0) : C) (Multiplicative.ofAdd (1, 0) : C)
      (Multiplicative.ofAdd (1, 1) : C)
  · constructor <;> decide +kernel
  · decide +kernel

private lemma type111 : hasModel (H := Q) (1, 1, 1) := by
  apply table _ (.a 2 : Q) (.a 1 : Q) (.xa 0 : Q)
  · constructor <;> decide +kernel
  · decide +kernel

/--
**The eight central extension classes of the Klein four group by a group of order two.**
For an ordered basis of the quotient and a fixed generator of the kernel, the two lift squares
and their commutator give three independent bits. The factor sets give distinct classes even
when their middle groups are isomorphic. There is one elementary abelian group, three abelian
groups of exponent four, three dihedral groups, and one quaternion group among the eight.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, II, Example 1.18(b) and Remark 1.19, pp. 65–66. Milne describes extension classes by section factor sets up to coboundary. The three-bit formula, enumeration and identifications of the middle groups are derived here.
-/
public theorem klein_four_central_extension_three_bit_factor_set :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    let T := ZMod 2 × ZMod 2 × ZMod 2
    let A := Rep.trivial (ZMod 2) G (ZMod 2)
    let form (t : T) (g h : G) :=
      t.1 * g.toAdd.1 * h.toAdd.1 + t.2.1 * g.toAdd.2 * h.toAdd.2 +
        t.2.2 * g.toAdd.2 * h.toAdd.1
    ∃ e : T ≃ H2 A,
      (∀ t, ∃ z : cocycles₂ A, (∀ g h, z (g, h) = form t g h) ∧ e t = H2π A z) ∧
        (∀ t : T,
          let mul (p q : T) : T :=
            (p.1 + q.1 + form t (Multiplicative.ofAdd p.2) (Multiplicative.ofAdd q.2),
              p.2.1 + q.2.1, p.2.2 + q.2.2)
          let isModel (H : Type) [Group H] := ∃ f : T ≃ H, ∀ p q, f (mul p q) = f p * f q
          (t.2.2 = 0 → t.1 = 0 → t.2.1 = 0 → isModel (Multiplicative T)) ∧
            (t.2.2 = 0 →
                (t.1 ≠ 0 ∨ t.2.1 ≠ 0) → isModel (Multiplicative (ZMod 4 × ZMod 2))) ∧
              (t.2.2 = 1 → (t.1 = 0 ∨ t.2.1 = 0) → isModel (DihedralGroup 4)) ∧
                (t.2.2 = 1 → t.1 = 1 → t.2.1 = 1 → isModel (QuaternionGroup 2))) := by
  refine
    ⟨Equiv.ofBijective cls ⟨inject, surj⟩, fun t =>
      ⟨⟨form t, form_ok t⟩, fun _ _ => rfl, rfl⟩, ?_⟩
  rintro ⟨a, b, c⟩
  change
    (_ → _ → _ → hasModel (H := E) _) ∧
      (_ → _ → hasModel (H := C) _) ∧
        (_ → _ → hasModel (H := D) _) ∧ (_ → _ → _ → hasModel (H := Q) _)
  have bits (x : B) : x = 0 ∨ x = 1 := by revert x; decide +kernel
  rcases bits a with rfl | rfl <;> rcases bits b with rfl | rfl <;>
        rcases bits c with rfl | rfl <;>
      first
      | simpa using type000
      | simpa using type001
      | simpa using type010
      | simpa using type011
      | simpa using type100
      | simpa using type101
      | simpa using type110
      | simpa using type111

end groupCohomology
