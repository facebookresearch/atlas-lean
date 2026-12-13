/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Coordinates
import Mathlib.Tactic

/-!
# Integral cycles of the projective cell grid in block coordinates
-/

public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularHomology.ProjectiveProduct
local notation "extend₀" => Function.ExtendByZero.hom _ Subtype.val
variable {m n : ℕ} {A : Type} [AddCommGroup A]

private lemma shear_add (co inv : Bool) (x y : Position m n → A) :
    shear co inv (x + y) = shear co inv x + shear co inv y := by
  funext z; cases co <;> cases inv <;> rcases z with ⟨i,j⟩ | a | a <;> try cases a
  all_goals simp only [shear, Bool.false_eq_true, ite_false, ite_true, Pi.add_apply, orient]
  all_goals (try split_ifs) <;> abel

def basis (co : Bool) (d : ℤ) : piece m n A co d ≃+ piece m n A co d where
  toFun x := ⟨shear co false x.val, shear_mem x⟩
  invFun y := ⟨shear co true y.val, shear_mem y⟩
  left_inv x := Subtype.ext (undo co false x.val)
  right_inv y := Subtype.ext (undo co true y.val)
  map_add' x y := Subtype.ext (shear_add co false x.val y.val)

lemma basis_zero (co : Bool) (d : ℤ) : basis co d (0 : (complex m n A co).X d) = 0 :=
  (basis (m := m) (n := n) (A := A) co d).map_zero

lemma read_adj (co : Bool) {i j : ℤ} (h : i = j + 1) (x : piece m n A co i) :
    ((complex m n A co).d i j x).val = differential co x.val := by subst i; exact read_d ..

lemma read_normal (co : Bool) {i j : ℤ} (h : i = j + 1) (x : piece m n A co i) :
    (basis co j ((complex m n A co).d i j x)).val = normal co (basis co i x).val := by
  change shear co false _ = _; rw [read_adj co h]; exact diagonal co x.val

def marksHom (co : Bool) (d : ℤ) : Marks m n co d A A →+ piece m n A co d :=
  AddMonoidHom.mk' (marked co d) fun x y => by
    apply Subtype.ext; funext z; refine by_positions co (P := fun z => _ = _) ?_ ?_ ?_ z
    · intro i j; change (marked co d (x+y)).val (.single i j) = _
      exact congrFun (map_add extend₀ x.1 y.1) (i,j)
    · intro a; change (marked co d (x+y)).val (dst co a) =
        (marked co d x).val (dst co a) + (marked co d y).val (dst co a)
      rw [marked_dst, marked_dst, marked_dst]; exact congrFun (map_add extend₀ x.2 y.2) a
    · intro a; change (marked co d (x+y)).val (src co a) =
        (marked co d x).val (src co a) + (marked co d y).val (src co a)
      rw [marked_src, marked_src, marked_src, add_zero]

abbrev representatives (co : Bool) (d : ℤ) : Marks m n co d A A →ₗ[ℤ] piece m n A co d :=
  ((basis co d).symm.toAddMonoidHom.comp (marksHom co d)).toIntLinearMap

lemma read_rep (co : Bool) (d : ℤ) (z : Marks m n co d A A) :
    basis co d (representatives (m := m) (n := n) (A := A) co d z) = marked co d z :=
  (basis co d).apply_symm_apply _

lemma rep_closed (co : Bool) (d : ℤ) (z : Marks m n co d A A) :
    (complex m n A co).d d (d - 1) (representatives (m := m) (n := n) (A := A) co d z) = 0 := by
  apply (basis co (d - 1)).injective; rw [basis_zero]; apply Subtype.ext
  rw [read_normal co (by omega), read_rep]; funext p
  refine by_positions co (P := fun p => normal co (marked co d z).val p = 0) ?_ ?_ ?_ p
  · intro i j; rfl
  · intro a; rw [normal_dst, marked_src, nsmul_zero]
  · intro a; exact normal_src co (marked co d z).val a

abbrev cycleClass (co : Bool) (d : ℤ) := (complex m n ℤ co).moduleCatHomologyClass
  (m := d - 1) (by simp) (representatives co d) (rep_closed co d)

/-- **Single and target coordinates represent every integral projective-product class.**
In the signed cellular model of a finite real projective product, integer coordinates on the
singletons and target ends of the independent doubling arrows map onto homology in each degree.
For the transposed differential the targets are the upper ends, with cohomological degree
recorded as the negative of the chain index.

Source: Derived here for the cellular computation posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 1, printed p. 280. -/
lemma classes_onto (m n : ℕ) (co : Bool) (d : ℤ) :
    Function.Surjective (cycleClass (m := m) (n := n) co d) := by
  unfold cycleClass; apply (complex m n ℤ co).moduleCatHomologyClass_surjective; intro x hx
  let y := basis co d x
  have hy := read_normal co (j := d - 1) (by omega) x
  rw [hx, basis_zero] at hy
  have hs (a : Arrow m n) : y.val (src co a) = 0 := by
    have h := congrFun hy (dst co a); rw [normal_dst] at h
    change (0 : ℤ) = 2 • y.val (src co a) at h; rw [two_nsmul] at h; omega
  refine ⟨(fun p => y.val (.single p.val.1 p.val.2), fun a => y.val (dst co a.val)), ?_⟩
  apply (basis co d).injective; rw [read_rep]; apply Subtype.ext; funext z
  refine by_positions co (P := fun z => _ = _) ?_ ?_ ?_ z
  · intro i j; rw [marked_free]; by_cases h : grade co (.single i j) = d
    · rw [extend_read, dite_eq_left h]
    · rw [show y.val (.single i j) = 0 from y.property _ h]
      exact (extend_read _ _).trans (dite_eq_right h)
  · intro a; rw [marked_dst]; by_cases h : grade co (dst co a) = d
    · rw [extend_read, dite_eq_left h]
    · rw [show y.val (dst co a) = 0 from y.property _ h]
      exact (extend_read _ _).trans (dite_eq_right h)
  · intro a; rw [marked_src]; exact (hs a).symm

end CellularHomology.ProjectiveProduct
