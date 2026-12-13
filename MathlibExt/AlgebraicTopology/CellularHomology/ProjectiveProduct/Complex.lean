/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Differential
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
import Mathlib.Tactic

/-!
# The finite cellular complex and its graded change of coordinates
-/

public noncomputable section
open CategoryTheory
namespace CellularHomology.ProjectiveProduct
variable {m n : ℕ} {A : Type} [AddCommGroup A]

-- Both arrows lower this signed grading; ordinary cohomological degree r is represented by -r.
@[expose]
def grade (co : Bool) (z : Position m n) : ℤ :=
  if co then -(weight z : ℤ) else weight z

@[expose]
def piece (m n : ℕ) (A : Type) [AddCommGroup A] (co : Bool) (d : ℤ) :
    AddSubgroup (Position m n → A) where
  carrier := {x | ∀ z, grade co z ≠ d → x z = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy z h := by simp [Pi.add_apply, hx z h, hy z h]
  neg_mem' hx z h := by simp [Pi.neg_apply, hx z h]

private lemma middle_grade (co : Bool) (p : Fin (m / 2)) (q : Fin (n / 2)) :
    grade co (.upper (.first p q)) = grade co (.lower (.second p q)) := by
  cases co <;> simp [grade, weight, start, low, high] <;> omega

lemma shear_mem {co inv : Bool} {d : ℤ} (x : piece m n A co d) :
    shear co inv x.val ∈ piece m n A co d := by
  have hx := x.property
  change ∀ z, grade co z ≠ d → x.val z = 0 at hx
  intro z hz; rcases z with ⟨i,j⟩ | a | a <;> try cases a
  all_goals first
    | exact hx _ hz
    | solve | simp [shear, orient, hx _ hz]
    | solve | simp [shear, hx _ hz, hx _ (by rwa [← middle_grade])]
    | solve | simp [shear, hx _ hz, hx _ (by rwa [middle_grade])]

lemma normal_mem (co : Bool) (d : ℤ) (x : piece m n A co (d + 1)) :
    normal co x.val ∈ piece m n A co d := by
  have hx := x.property
  change ∀ z, grade co z ≠ d + 1 → x.val z = 0 at hx
  intro z hz; cases co <;> rcases z with ⟨i,j⟩ | a | a <;> simp only [normal, Bool.false_eq_true,
    ite_false, ite_true] <;> rw [hx, nsmul_zero] <;> simp [grade, weight] at * <;> omega

private lemma differential_add (co : Bool) (x y : Position m n → A) :
    differential co (x+y) = differential co x + differential co y := by
  funext z; cases co <;> rcases z with ⟨i,j⟩ | a | a <;> try cases a
  all_goals simp only [differential, Bool.false_eq_true, ite_false, ite_true, Pi.add_apply,
    orient, two_nsmul]
  all_goals (try split_ifs) <;> abel

private lemma differential_mem (co : Bool) (d : ℤ) (x : piece m n A co (d + 1)) :
    differential co x.val ∈ piece m n A co d := by
  let y : piece m n A co (d + 1) := ⟨shear co false x.val, shear_mem x⟩
  let w : piece m n A co d := ⟨normal co y.val, normal_mem co d y⟩
  have e : shear co true (normal co (shear co false x.val)) = differential co x.val := by
    rw [← diagonal]; exact undo co false _
  rw [← e]; exact shear_mem w

def step (co : Bool) (d : ℤ) : piece m n A co (d + 1) →+ piece m n A co d :=
  AddMonoidHom.mk' (fun x => ⟨differential co x.val, differential_mem co d x⟩)
    (fun x y => Subtype.ext (differential_add co x.val y.val))

abbrev complex (m n : ℕ) (A : Type) [AddCommGroup A] (co : Bool) :
    ChainComplex (ModuleCat ℤ) ℤ := ChainComplex.of
  (fun d => ModuleCat.of ℤ (piece m n A co d)) (fun d => ModuleCat.ofHom (step co d).toIntLinearMap)
  (fun d => by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
               exact Subtype.ext (square_zero co _))

lemma read_d (co : Bool) (d : ℤ) (x : piece m n A co (d + 1)) :
    ((complex m n A co).d (d + 1) d x).val = differential co x.val := by
  have e : (complex m n A co).d (d + 1) d = ModuleCat.ofHom (step co d).toIntLinearMap :=
    ChainComplex.of_d (fun i => ModuleCat.of ℤ (piece m n A co i))
      (fun i => ModuleCat.ofHom (step (m := m) (n := n) (A := A) co i).toIntLinearMap) d
  rw [e]; rfl

end CellularHomology.ProjectiveProduct
