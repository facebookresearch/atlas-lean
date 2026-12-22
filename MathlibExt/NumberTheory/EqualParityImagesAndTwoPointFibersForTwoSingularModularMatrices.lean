/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # The parity obstruction for two singular residue matrices -/

namespace MetaMathlibExt
private abbrev A (z : ZMod 10 × ZMod 10) : ZMod 10 × ZMod 10 := (z.1+3*z.2,z.1+z.2)
private abbrev B (z : ZMod 14 × ZMod 14) : ZMod 14 × ZMod 14 := (z.1+4*z.2,3*z.1+2*z.2)
private lemma cardFiber {V : Type*} [AddCommGroup V] (f : V →+ V) {y z : V} (h : f z = y) :
    Nat.card {v // f v=y}=Nat.card {v // f v=0} := by
  apply Nat.card_congr
  exact { toFun := fun v ↦ ⟨v.val-z,by rw [map_sub,v.property,h,sub_self]⟩
          invFun := fun v ↦ ⟨v.val+z,by rw [map_add,v.property,h,zero_add]⟩
          left_inv := fun v ↦ Subtype.ext (sub_add_cancel ..)
          right_inv := fun v ↦ Subtype.ext (add_sub_cancel_right ..) }
private lemma sizes {V : Type*} [AddCommGroup V] (f : V →+ V) (P : V → Prop) [DecidablePred P]
    (k : V) (ne : k ≠ 0) (ker : ∀ v, f v = 0 ↔ v = 0 ∨ v = k)
    (img : ∀ y, (∃ v, f v = y) ↔ P y) (y : V) :
    Nat.card {v // f v=y}=if P y then 2 else 0 := by
  classical
  by_cases h : P y
  · obtain ⟨z,H⟩ := (img y).mpr h; rw [ite_eq_left h,cardFiber f H]
    let e : Bool → {v // f v=0} := fun b ↦ if b then ⟨k,(ker k).mpr (Or.inr rfl)⟩ else
      ⟨0,map_zero f⟩
    have bij : Function.Bijective e := by
      constructor
      · intro a b E; cases a <;> cases b <;> simp_all [e,eq_comm]
      · rintro ⟨v,E⟩; rcases (ker v).mp E with rfl|rfl
        · exact ⟨false,rfl⟩
        · exact ⟨true,rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective e bij),Nat.card_eq_fintype_card]; decide
  · rw [ite_eq_right h]; let _ : IsEmpty {v // f v=y} := ⟨fun v ↦ h ((img y).mp ⟨v.val,v.property⟩)⟩
    simp
private def a : (ZMod 10 × ZMod 10) →+ (ZMod 10 × ZMod 10) where
  toFun := A
  map_zero' := rfl
  map_add' x y := by ext <;> dsimp [A] <;> ring
private def b : (ZMod 14 × ZMod 14) →+ (ZMod 14 × ZMod 14) where
  toFun := B
  map_zero' := rfl
  map_add' x y := by ext <;> dsimp [B] <;> ring

/-- **Two singular modular matrices have equal-parity images and two-point nonempty fibers.**
For $A=\begin{pmatrix}1&3\\1&1\end{pmatrix}$ over $\mathbb Z/10\mathbb Z$ and
$B=\begin{pmatrix}1&4\\3&2\end{pmatrix}$ over $\mathbb Z/14\mathbb Z$, the determinants $8$ and $4$
are nonzero but not units. Acting on column vectors, the kernel of $A$ is $\{(0,0),(5,5)\}$ and the
kernel of $B$ is $\{(0,0),(0,7)\}$. Each image consists exactly of the pairs whose entries have
equal parity (as least nonnegative residues); $A$ has $50$ distinct outputs and $B$ has $98$. For
either map, a target has two preimages if its coordinates agree modulo $2$ and none otherwise.

Source: K. Conrad, [*Modular arithmetic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/modarith.pdf),
Examples 5.7–5.8, pp. 8–9. The kernel, parity, image and fiber counts are derived here. -/
public theorem equal_parity_images_and_two_point_fibers_for_two_singular_modular_matrices :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 10) := !![1,3;1,1]
    let B : Matrix (Fin 2) (Fin 2) (ZMod 14) := !![1,4;3,2]
    let F (v : ZMod 10 × ZMod 10) := let w := A.mulVec ![v.1,v.2]; (w 0,w 1)
    let G (v : ZMod 14 × ZMod 14) := let w := B.mulVec ![v.1,v.2]; (w 0,w 1)
    A.det=8 ∧ B.det=4 ∧ ¬IsUnit A ∧ ¬IsUnit B ∧
    (∀ v, F v=0 ↔ v=0 ∨ v=(5,5)) ∧ (∀ v, G v=0 ↔ v=0 ∨ v=(0,7)) ∧
    (Set.range F).ncard=50 ∧ (Set.range G).ncard=98 ∧
    (∀ y, y∈Set.range F ↔ y.1.val%2=y.2.val%2) ∧ (∀ y, y∈Set.range G ↔ y.1.val%2=y.2.val%2) ∧
    (∀ y, Nat.card {v // F v=y}=if y.1.val%2=y.2.val%2 then 2 else 0) ∧
    ∀ y, Nat.card {v // G v=y}=if y.1.val%2=y.2.val%2 then 2 else 0 := by
  let P {n : ℕ} (v : ZMod n × ZMod n) := v.1.val%2=v.2.val%2
  have K : ∀ v, a v=0 ↔ v=0 ∨ v=(5,5) := by decide +kernel
  have J : ∀ v, b v=0 ↔ v=0 ∨ v=(0,7) := by decide +kernel
  have F : ∀ y, (∃ v, a v=y) ↔ P y := by decide +kernel
  have G : ∀ y, (∃ v, b v=y) ↔ P y := by decide +kernel
  have ra : Set.range a={y | P y} := Set.ext F; have rb : Set.range b={y | P y} := Set.ext G
  have toA (z : ZMod 10 × ZMod 10) :
      ((!![1,3;1,1] : Matrix (Fin 2) (Fin 2) (ZMod 10)).mulVec ![z.1,z.2]) =
        ![(a z).1,(a z).2] := by
    funext i; fin_cases i <;> simp [a,A,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have toB (z : ZMod 14 × ZMod 14) :
      ((!![1,4;3,2] : Matrix (Fin 2) (Fin 2) (ZMod 14)).mulVec ![z.1,z.2]) =
        ![(b z).1,(b z).2] := by
    funext i; fin_cases i <;> simp [b,B,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  dsimp only; simp_rw [toA,toB]; dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have pA : ¬IsUnit (!![1,3;1,1] : Matrix (Fin 2) (Fin 2) (ZMod 10)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change ¬IsUnit ((8:ℕ):ZMod 10); rw [ZMod.isUnit_iff_coprime]; decide
  have pB : ¬IsUnit (!![1,4;3,2] : Matrix (Fin 2) (Fin 2) (ZMod 14)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    change ¬IsUnit ((4:ℕ):ZMod 14); rw [ZMod.isUnit_iff_coprime]; decide
  refine ⟨by decide +kernel,by decide +kernel,pA,pB,K,J,?_,?_,F,G,sizes a P _ (by decide) K F,
    sizes b P _ (by decide) J G⟩
  · change (Set.range a).ncard=50; rw [ra,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype P).trans (by decide +kernel)
  · change (Set.range b).ncard=98; rw [rb,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype P).trans (by decide +kernel)

end MetaMathlibExt
