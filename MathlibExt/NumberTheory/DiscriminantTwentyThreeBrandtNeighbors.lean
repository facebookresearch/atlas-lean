/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open scoped Quaternion
open Matrix

namespace MetaMathlibExt
namespace TwentyThreeBrandt

private abbrev Q := ℍ[ℚ,(-1:ℚ),(-23:ℚ)]
private abbrev V := Fin 4 → ℤ
private def basis : Fin 3 → Fin 4 → Q :=
  ![![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1/2, 0, 1/2, 0⟩, ⟨0, 1/2, 0, 1/2⟩],
    ![⟨2, 0, 0, 0⟩, ⟨0, 3/2, 0, 1/2⟩, ⟨1/2, 0, 1/2, 0⟩, ⟨0, 1, 0, 1⟩],
    ![⟨1, 3, 0, 1⟩, ⟨0, 3, 0, 0⟩, ⟨1/2, 1/2, 1/2, 1/2⟩, ⟨0, 3/2, 0, 3/2⟩]]
private def gen {A : Type*} [AddCommGroup A] (b : Fin 4 → A) : V →ₗ[ℤ] A :=
  ∑ i, (LinearMap.proj i).smulRight (b i)
private lemma gen_apply {A : Type*} [AddCommGroup A] (b : Fin 4 → A) (v : V) :
    gen b v=∑ i, v i • b i := by simp [gen]
/-- Integer coordinates of elements of the three right ideals in their lattice bases. -/
public noncomputable def embed (h : Fin 3) : (Fin 4 → ℤ) →ₗ[ℤ] ℍ[ℚ,(-1:ℚ),(-23:ℚ)] := gen (basis h)
private def inclCoef : Fin 3 → Fin 4 → V := ![
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
  ![![2, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 2]],
  ![![1, 2, 0, 2], ![0, 3, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 3]]]
private def toO (h : Fin 3) := gen (inclCoef h)
private def multCoef : Fin 3 → Fin 4 → Fin 4 → V := ![
  ![
    ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, 0, 1, 0], ![0, 1, 0, -1], ![-6, 0, 1, 0], ![0, 6, 0, 0]],
    ![![0, 0, 0, 1], ![-1, 0, 1, 0], ![0, -6, 0, 1], ![-6, 0, 0, 0]]],
  ![
    ![![1, 0, 0, 0], ![0, 2, 0, -1], ![0, 0, 2, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![-1, 0, 1, 0], ![0, -6, 0, 4], ![-3, 0, -1, 0]],
    ![![0, 0, 1, 0], ![0, 1, 0, -1], ![-3, 0, 1, 0], ![0, 6, 0, -3]],
    ![![0, 0, 0, 1], ![-1, 0, 2, 0], ![0, -12, 0, 7], ![-6, 0, 0, 0]]],
  ![
    ![![1, 0, 0, 0], ![-4, 3, 2, 2], ![0, -4, 1, 1], ![-12, 8, -2, 9]],
    ![![0, 1, 0, 0], ![-3, 2, 0, 2], ![0, 0, 0, 1], ![0, 0, -3, 1]],
    ![![0, 0, 1, 0], ![-1, 1, 1, 0], ![-6, 2, 1, 4], ![-6, 6, 0, 4]],
    ![![0, 0, 0, 1], ![-3, 2, 3, 1], ![0, -6, 0, 1], ![-18, 12, 0, 12]]]]
private def times (h : Fin 3) (x y : V) : V := gen (fun i => gen (multCoef h i) y) x
private lemma onBasis (h : Fin 3) (x : V) : embed h x=∑ i, x i • basis h i := gen_apply ..
private def decode (h : Fin 3) (x : Q) : Fin 4 → ℚ :=
  ![![(1)*x.re+(-1)*x.imJ, (1)*x.imI+(-1)*x.imK, (2)*x.imJ, (2)*x.imK],
    ![(1/2)*x.re+(-1/2)*x.imJ, (1)*x.imI+(-1)*x.imK, (2)*x.imJ, (-1/2)*x.imI+(3/2)*x.imK],
    ![(1)*x.re+(-1)*x.imJ, (-2/3)*x.re+(1/3)*x.imI+(2/3)*x.imJ+(-1/3)*x.imK, (2)*x.imJ,
      (-2/3)*x.re+(2/3)*x.imK]] h
private lemma decode_embed (h : Fin 3) (v : V) (i) : decode h (embed h v) i=(v i:ℚ) := by
  fin_cases h <;> fin_cases i <;> simp [decode,onBasis,basis,Fin.sum_univ_four,zsmul_eq_mul] <;>
    ring
private lemma emb_inj (h : Fin 3) : Function.Injective (embed h) := by
  intro x y eq; funext i; apply Int.cast_injective (α:=ℚ)
  rw [←decode_embed h x i,eq,decode_embed]
private lemma embed_toO (h : Fin 3) (v : V) : embed 0 (toO h v)=embed h v := by
  rw [toO,gen_apply,map_sum,onBasis]; apply Finset.sum_congr rfl; intro i _; rw [map_smul]
  congr 1; fin_cases h <;> fin_cases i <;> apply QuaternionAlgebra.ext <;> decide +kernel
private lemma mult (h : Fin 3) (x y : V) : embed h (times h x y)=embed h x*embed 0 y := by
  have cert (h : Fin 3) (i j : Fin 4) : embed h (multCoef h i j)=basis h i*basis 0 j := by
    apply QuaternionAlgebra.ext
    all_goals revert h i j; decide +kernel
  rw [times,gen_apply,map_sum,onBasis h x,onBasis 0 y,Finset.sum_mul]; apply Finset.sum_congr rfl
  intro i _; rw [map_smul,smul_mul_assoc,gen_apply,map_sum,Finset.mul_sum]; congr 1
  apply Finset.sum_congr rfl; intro j _; rw [map_smul,cert,mul_smul_comm]

private def n (e : Bool) : ℕ := if e then 3 else 2
local instance nonzeroMod (e : Bool) : NeZero (n e) := ⟨by cases e <;> decide⟩
private abbrev k (e : Bool) := ZMod (n e)
private abbrev W (e : Bool) := Fin 4 → k e
private abbrev M (e : Bool) := Matrix (Fin 2) (Fin 2) (k e)
private def rm : Fin 2 → Fin 3 → Fin 4 → Matrix (Fin 2) (Fin 2) ℤ := ![
  ![![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 0; 0, 0], !![0, 0; 1, 0]],
    ![!![0, 0; 0, 1], !![0, 1; 0, 0], !![1, 0; 0, 1], !![0, 0; 1, 0]],
    ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 0; 1, 0], !![0, 0; 1, 0]]],
  ![![!![1, 0; 0, 1], !![0, 2; 1, 0], !![1, 0; 0, 0], !![0, 0; 1, 0]],
    ![!![2, 0; 0, 2], !![0, 2; 2, 0], !![1, 0; 0, 0], !![0, 0; 2, 0]],
    ![!![1, 1; 0, 2], !![0, 0; 1, 1], !![1, 0; 0, 1], !![0, 0; 1, 0]]]]
private def en (e : Bool) : Fin 2 := if e then 1 else 0
private def basisMod (e : Bool) (h : Fin 3) (i : Fin 4) : M e := (rm (en e) h i).map Int.cast
private def fm (e : Bool) (h : Fin 3) (x : W e) : M e := ∑ i, x i • basisMod e h i
private def reduce (e : Bool) (h : Fin 3) : V →ₗ[ℤ] M e := gen (basisMod e h)
private lemma modulo (e : Bool) (h : Fin 3) (x : V) : reduce e h x=fm e h (fun i => (x i:k e)) := by
  rw [reduce,gen_apply,fm]; apply Finset.sum_congr rfl; intro i _
  exact (Int.cast_smul_eq_zsmul ..).symm
private def invRM : Fin 2 → Fin 3 → Fin 4 → Fin 4 → ℤ := ![
  ![
    ![![0, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 0, 1], ![1, 0, 1, 0]],
    ![![1, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]],
    ![![0, 0, 1, 1], ![0, 1, 0, 1], ![0, 0, 0, 1], ![1, 0, 1, 1]]],
  ![
    ![![0, 0, 1, 0], ![0, 2, 0, 1], ![0, 0, 0, 1], ![1, 0, 2, 0]],
    ![![0, 0, 1, 0], ![0, 2, 0, 1], ![0, 0, 0, 2], ![2, 0, 2, 0]],
    ![![0, 2, 1, 1], ![1, 2, 2, 1], ![0, 0, 0, 1], ![0, 1, 0, 2]]]]
private def back (e : Bool) (h : Fin 3) (a : M e) : W e := fun j =>
  ∑ u : Fin 2, ∑ v : Fin 2, a u v*(invRM (en e) h ⟨2*u.val+v.val,by omega⟩ j:k e)
private lemma nonsing (e : Bool) (h : Fin 3) : Function.Bijective (fm e h) := by
  have l : Function.LeftInverse (back e h) (fm e h) := by
    unfold Function.LeftInverse
    cases e <;> fin_cases h <;> decide +kernel
  have r : Function.RightInverse (back e h) (fm e h) := by
    unfold Function.RightInverse Function.LeftInverse
    cases e <;> fin_cases h <;> decide +kernel
  exact ⟨l.injective,r.surjective⟩
private lemma sur (e : Bool) (h : Fin 3) : Function.Surjective (reduce e h) := by
  intro m; obtain ⟨x,hx⟩ := (nonsing e h).2 m
  use fun i => ((x i).val:ℤ); rw [modulo]; simpa using hx
private lemma ker (e : Bool) (h : Fin 3) {x : V} (hx : reduce e h x = 0) :
    ∃ v : V, x=(n e:ℤ) • v := by
  rw [modulo] at hx
  have H : (fun i => (x i:k e))=0 := (nonsing e h).1 (hx.trans (by simp [fm]))
  have d (i : Fin 4) := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun H i)
  choose v hv using d; exact ⟨v,funext hv⟩
private lemma equivariant (e : Bool) (h : Fin 3) (x y : V) :
    reduce e h (times h x y)=reduce e h x*reduce e 0 y := by
  have cert (i j : Fin 4) : reduce e h (multCoef h i j)=basisMod e h i*basisMod e 0 j := by
    cases e <;> fin_cases h <;> revert i j <;> decide +kernel
  have E (h : Fin 3) (v : V) : reduce e h v=∑ i, v i • basisMod e h i := gen_apply ..
  rw [times,gen_apply,map_sum,E h x,E 0 y,Finset.sum_mul]; apply Finset.sum_congr rfl
  intro i _; rw [map_smul,smul_mul_assoc,gen_apply,map_sum,Finset.mul_sum]; congr 1
  apply Finset.sum_congr rfl; intro j _; rw [map_smul,cert,mul_smul_comm]


private abbrev Line (e : Bool) := Fin (n e+1)
private abbrev Col (e : Bool) := Fin 2 → k e
private def fn (e : Bool) (j : Line e) (v : Col e) : k e :=
  if j.val=n e then v 1 else v 0-(j.val:k e)*v 1
private def defect (e : Bool) (j : Line e) (m : M e) : Col e := fun i => fn e j (fun l => m l i)
private def defectHom (e : Bool) (j : Line e) : M e →ₗ[ℤ] Col e where
  toFun := defect e j
  map_add' x y := by funext i; simp [defect,fn]; split <;> ring
  map_smul' t x := by funext i; simp [defect,fn,zsmul_eq_mul]; split <;> ring
private def lineKer (e : Bool) (h : Fin 3) (j : Line e) : Submodule ℤ V :=
  ((defectHom e j).comp (reduce e h)).ker
private lemma defective (e : Bool) (j : Line e) : Function.Surjective (defect e j) := by
  cases e <;> revert j <;> decide +kernel
private lemma indexKer (e : Bool) (h : Fin 3) (j : Line e) :
    (lineKer e h j).toAddSubgroup.index=n e^2 := by
  let f := ((defectHom e j).comp (reduce e h)).toAddMonoidHom
  have sur' : Function.Surjective f := (defective e j).comp (sur e h)
  change f.ker.index=_; rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr sur',
    Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  cases e <;> simp [Col,k,n,Nat.card_eq_fintype_card]
private lemma lineKer_inj (e : Bool) (h : Fin 3) : Function.Injective (lineKer e h) := by
  intro i j eq
  have H (m : M e) : defect e i m=0 ↔ defect e j m=0 := by
    obtain ⟨x,rfl⟩ := sur e h m; exact SetLike.ext_iff.mp eq x
  have uniq (e : Bool) : ∀ (i j : Line e), (∀ m, defect e i m=0 ↔ defect e j m=0) → i=j := by
    cases e <;> decide +kernel
  exact uniq e i j H
private def stable (h : Fin 3) (L : Submodule ℤ V) : Prop :=
  ∀ x ∈ L, ∀ y : V, times h x y ∈ L
private lemma right_stable (e : Bool) (h : Fin 3) (j : Line e) : stable h (lineKer e h j) := by
  intro x hx y; change defect e j (reduce e h (times h x y))=0; rw [equivariant]
  change defect e j (reduce e h x)=0 at hx
  have H (a b : M e) (ha : defect e j a=0) : defect e j (a*b)=0 := by
    funext i; have h0 := congrFun ha 0; have h1 := congrFun ha 1
    dsimp only [defect,fn,Matrix.mul_apply,Fin.sum_univ_two,Pi.zero_apply] at h0 h1 ⊢
    split_ifs at h0 h1 ⊢ <;> simp only [Fin.sum_univ_two] <;> linear_combination b 0 i*h0+b 1 i*h1
  exact H _ _ hx
private def singleCol {e : Bool} (v : Col e) (j : Fin 2) : M e := fun i l => if l=j then v i else 0
private lemma singleProd {e : Bool} (m : M e) (j l : Fin 2) :
    m*Matrix.single j l 1=singleCol (fun i => m i j) l := by
  apply Matrix.ext; intro i b; by_cases eq : b=l
  · subst b; simp [singleCol]
  · rw [Matrix.mul_single_apply_of_ne (1:k e) j l i b eq m]; simp [singleCol,eq]
private def spans (e : Bool) (v w z : Col e) : Bool :=
  decide (∃ a b : k e, z=a • v+b • w)
private def lineWorks (e : Bool) (j : Line e) (v : Col e) : Bool :=
  decide (fn e j v=0 ∧ ∀ w : Col e, fn e j w≠0 → ∀ z, spans e v w z=true)
private lemma properLine {e : Bool} (S : Submodule ℤ (M e)) (proper : S ≠ ⊤)
    (stableM : ∀ m ∈ S, ∀ b : M e, m*b ∈ S) : ∃ j : Line e, ∀ m ∈ S, defect e j m=0 := by
  let D : Submodule (k e) (Col e) := {
    carrier := {v | singleCol v 0 ∈ S}
    zero_mem' := by
      change singleCol (0:Col e) 0 ∈ S
      rw [show singleCol (0:Col e) 0=0 by apply Matrix.ext; intro i j; simp [singleCol]]
      exact S.zero_mem
    add_mem' := fun {v w} hv hw => by
      have H := S.add_mem hv hw
      change singleCol (v+w) 0 ∈ S
      have eq : singleCol (v+w) 0=singleCol v 0+singleCol w 0 := by
        apply Matrix.ext; intro i j; by_cases eq : j=0 <;> simp [singleCol,eq]
      exact eq.symm ▸ H
    smul_mem' := fun t v hv => by
      have H := S.smul_mem (t.val:ℤ) hv
      change singleCol (t • v) 0 ∈ S
      have eq : singleCol (t • v) 0=(t.val:ℤ) • singleCol v 0 := by
        apply Matrix.ext; intro i j; by_cases eq : j=0 <;> simp [singleCol,eq,zsmul_eq_mul]
      exact eq.symm ▸ H }
  have col (m : M e) (hm : m ∈ S) (j : Fin 2) : (fun i => m i j) ∈ D := by
    change singleCol _ 0 ∈ S; rw [←singleProd]; exact stableM _ hm _
  have pr : D≠⊤ := by
    intro top; apply proper; apply top_unique; intro m _
    have mem (j : Fin 2) : singleCol (fun i => m i j) 0 ∈ S :=
      (show (fun i => m i j) ∈ D by rw [top]; trivial)
    have H := S.add_mem (mem 0) (stableM _ (mem 1) (Matrix.single 0 1 1)); rw [singleProd] at H
    convert H using 1; apply Matrix.ext; intro i j; fin_cases j <;> simp [singleCol]
  by_cases zero : D=⊥
  · use ⟨0,by omega⟩; intro m hm; funext i; have H := col m hm i; rw [zero] at H
    have z : (fun j => m j i)=0 := H; change fn _ _ _=0; rw [z]; simp [fn]
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot zero
  have table (e : Bool) (v : Col e) (hn : v≠0) : ∃ j : Line e, fn e j v=0 ∧
      ∀ w : Col e, fn e j w≠0 → ∀ z : Col e, ∃ a b : k e, z=a • v+b • w := by
    have ok (e : Bool) : ∀ v : Col e, v≠0 → ∃ j, lineWorks e j v=true := by
      cases e <;> decide +kernel
    obtain ⟨j,hj⟩ := ok e v hn
    simpa only [lineWorks,spans,decide_eq_true_eq] using
      (show ∃ j, lineWorks e j v=true from ⟨j,hj⟩)
  obtain ⟨j,_,H⟩ := table e v ne; use j; intro m hm; funext i
  by_contra bad; apply pr; apply top_unique; intro z _
  obtain ⟨a,b,rfl⟩ := H (fun t => m t i) bad z
  exact D.add_mem (D.smul_mem _ hv) (D.smul_mem _ (col m hm i))
private lemma exhaustive (e : Bool) (h : Fin 3) (L : Submodule ℤ V)
    (index : L.toAddSubgroup.index = n e ^ 2) (st : stable h L) : ∃ j, L = lineKer e h j := by
  let f := reduce e h; let S := L.map f
  have proper : S≠⊤ := by
    intro H
    have lift (x : V) : ∃ y ∈ L, ∃ z : V, x=y+(n e:ℤ) • z := by
      obtain ⟨y,hy,eq⟩ : f x ∈ S := H ▸ Submodule.mem_top
      have hh : f (x-y)=0 := by rw [map_sub,eq,sub_self]
      obtain ⟨z,hz⟩ := ker e h hh; exact ⟨y,hy,z,by rw [←hz]; abel⟩
    have all : L=⊤ := by
      apply top_unique; intro x _; obtain ⟨y,hy,z,hz⟩ := lift x; obtain ⟨u,hu,w,hw⟩ := lift z
      rw [hz,hw,smul_add,←mul_smul]; refine L.add_mem hy (L.add_mem (L.smul_mem _ hu) ?_)
      have t := L.toAddSubgroup.nsmul_index_mem w; rw [index] at t
      rw [←Nat.cast_mul]; change n e^2 • w ∈ L at t; rw [sq] at t; exact_mod_cast t
    rw [all] at index; cases e <;> norm_num [n] at index
  have right (a : M e) (ha : a ∈ S) (b : M e) : a*b ∈ S := by
    obtain ⟨x,hx,rfl⟩ := ha; obtain ⟨y,rfl⟩ := sur e 0 b
    exact ⟨_,st _ hx y,equivariant ..⟩
  obtain ⟨j,hj⟩ := properLine S proper right
  have le : L≤lineKer e h j := fun x hx => hj _ ⟨x,hx,rfl⟩
  refine ⟨j,?_⟩; apply SetLike.ext'; change (L.toAddSubgroup:Set V)=(lineKer e h j).toAddSubgroup
  congr 1
  have step := AddSubgroup.relIndex_mul_index (H:=L.toAddSubgroup)
    (K:=(lineKer e h j).toAddSubgroup) le
  rw [index,indexKer] at step
  have nz : 0<n e^2 := by cases e <;> decide
  have one : L.toAddSubgroup.relIndex (lineKer e h j).toAddSubgroup=1 :=
    Nat.eq_of_mul_eq_mul_right nz (step.trans (one_mul _).symm)
  exact le_antisymm le ((AddSubgroup.relIndex_eq_one.mp one))


private def label : Fin 2 → Fin 3 → Fin 4 → Fin 3 := ![
  ![![1, 0, 1, 1], ![0, 2, 1, 0], ![1, 1, 1, 1]],
  ![![1, 2, 2, 1], ![1, 1, 1, 0], ![0, 0, 0, 2]]]
private def mults : Fin 2 → Fin 3 → Fin 4 → Q := ![
  ![![⟨0, -1, 0, 0⟩, ⟨-1, -1, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩],
    ![⟨-2, 0, 0, 0⟩, ⟨-2/3, 1/2, 0, 1/6⟩, ⟨0, -3/4, 0, -1/4⟩, ⟨-2, 0, 0, 0⟩],
    ![⟨-3/4, -1, -1/4, 0⟩, ⟨-1/4, 1/4, 1/4, -1/4⟩, ⟨-1, -3/4, 0, -1/4⟩, ⟨-3/4, -1, -1/4, 0⟩]],
  ![![⟨-1/4, 0, 1/4, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨-1/3, -1/2, 0, -1/6⟩, ⟨0, -1/4, 0, 1/4⟩],
    ![⟨0, -5/4, 0, 1/4⟩, ⟨-1, -3/4, 0, -1/4⟩, ⟨-1, 3/4, 0, 1/4⟩, ⟨0, -1/2, 0, 1/2⟩],
    ![⟨-3, 0, 0, 0⟩, ⟨-3/2, -1, 1/2, 0⟩, ⟨-1, -3/2, 0, 1/2⟩, ⟨-3/2, -1/3, 1/6, 0⟩]]]
private def forward : Fin 2 → Fin 3 → Fin 4 → Fin 4 → V := ![
  ![
    ![
      ![![0, -2, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, -1], ![0, 0, 2, 0]],
      ![![-1, -1, 0, 0], ![1, -1, 0, 0], ![0, 0, -1, -1], ![0, 0, 1, -1]],
      ![![-2, 0, 0, 0], ![0, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, -2]],
      ![![0, -2, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, -1], ![0, 0, 2, 0]]],
    ![
      ![![-1, 0, 0, 0], ![0, -2, 0, 1], ![0, 0, -2, 0], ![0, 0, 0, -1]],
      ![![-3, -1, 0, 0], ![-1, -2, 1, 1], ![-1, -2, -1, 1], ![-3, 0, -1, -1]],
      ![![0, -1, 0, 0], ![2, 0, 0, 0], ![0, 3, 0, -2], ![3, 0, 1, 0]],
      ![![-1, 0, 0, 0], ![0, -2, 0, 1], ![0, 0, -2, 0], ![0, 0, 0, -1]]],
    ![
      ![![-1, 0, -1, 1], ![1, -2, 1, -1], ![3, -2, -1, -2], ![0, -2, 2, -1]],
      ![![-1, 1, 1, 0], ![3, -1, -1, -2], ![-3, 3, 0, 2], ![6, -2, -1, -4]],
      ![![-2, 1, 0, 1], ![4, -3, 0, -3], ![0, 1, -1, 0], ![6, -4, 1, -5]],
      ![![-1, 0, -1, 1], ![1, -2, 1, -1], ![3, -2, -1, -2], ![0, -2, 2, -1]]]],
  ![
    ![
      ![![-1, 0, 1, 0], ![0, 3, 0, -1], ![-3, 0, 0, 0], ![0, 6, 0, -1]],
      ![![-1, -2, 0, -2], ![0, -3, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -3]],
      ![![5, -1, 0, -1], ![2, -1, -1, 0], ![2, 2, 0, -1], ![6, 0, 1, -1]],
      ![![0, -1, 0, 1], ![-3, 0, 1, 0], ![0, -3, 0, 0], ![-6, 0, 1, 0]]],
    ![
      ![![0, -3, 0, 2], ![-1, 0, 2, 0], ![0, -3, 0, 1], ![-3, 0, 3, 0]],
      ![![-1, -1, 0, 0], ![2, -1, 0, 0], ![0, 3, -1, -2], ![3, 0, 1, -1]],
      ![![-1, 1, 0, 0], ![-2, -1, 0, 0], ![0, -3, -1, 2], ![-3, 0, -1, -1]],
      ![![0, -1, 0, 1], ![0, 0, 1, 0], ![0, -6, 0, 3], ![-3, 0, 1, 0]]],
    ![
      ![![-3, 2, 0, 2], ![0, -1, 0, 0], ![0, 0, -3, 1], ![0, 0, 0, -1]],
      ![![-2, 1, 1, 1], ![1, -1, 0, -1], ![-6, 4, -1, 4], ![0, 2, 1, -1]],
      ![![-1, 0, 0, 1], ![1, -1, 1, -1], ![0, -2, -1, 0], ![-6, 4, 2, 3]],
      ![![-1, 1, 1, -1], ![1, -2, 0, -1], ![-2, 2, -1, 1], ![0, 2, 1, -2]]]]]
private def reverse : Fin 2 → Fin 3 → Fin 4 → Fin 4 → V := ![
  ![
    ![
      ![![0, 2, 0, -1], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -2, 0]],
      ![![-1, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, -1, 1], ![0, 0, -1, -1]],
      ![![-1, 0, 0, 0], ![0, -2, 0, 1], ![0, 0, -2, 0], ![0, 0, 0, -1]],
      ![![0, 2, 0, -1], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -2, 0]]],
    ![
      ![![-2, 0, 0, 0], ![0, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, -2]],
      ![![-2, 1, 0, 1], ![4, -3, 0, -3], ![0, 1, -1, 0], ![6, -4, 1, -5]],
      ![![0, 1, 0, 0], ![-2, 0, 0, 0], ![0, -3, 0, 2], ![-3, 0, -1, 0]],
      ![![-2, 0, 0, 0], ![0, -1, 0, -1], ![0, 0, -1, 0], ![0, 0, 0, -2]]],
    ![
      ![![-1, 4, -1, -3], ![-1, -1, 0, 0], ![-1, 2, -1, -1], ![0, 6, -2, -4]],
      ![![-2, -5, 1, 3], ![0, -1, 1, 1], ![0, -4, 0, 2], ![-3, -6, 1, 3]],
      ![![-3, -1, 0, 0], ![-1, -2, 1, 1], ![-1, -2, -1, 1], ![-3, 0, -1, -1]],
      ![![-1, 4, -1, -3], ![-1, -1, 0, 0], ![-1, 2, -1, -1], ![0, 6, -2, -4]]]],
  ![
    ![
      ![![0, 0, -1, 0], ![0, -1, 0, 1], ![3, 0, -1, 0], ![0, -6, 0, 3]],
      ![![-3, 2, 0, 2], ![0, -1, 0, 0], ![0, 0, -3, 1], ![0, 0, 0, -1]],
      ![![-1, 1, 0, 1], ![-2, 1, 1, 1], ![0, -2, -1, 1], ![-6, 4, -1, 4]],
      ![![0, 1, 0, -1], ![0, 0, -1, 0], ![0, 6, 0, -3], ![3, 0, -1, 0]]],
    ![
      ![![0, 3, 0, -2], ![1, 0, -2, 0], ![0, 3, 0, -1], ![3, 0, -3, 0]],
      ![![-1, 1, 0, 0], ![-2, -1, 0, 0], ![0, -3, -1, 2], ![-3, 0, -1, -1]],
      ![![-1, -1, 0, 0], ![2, -1, 0, 0], ![0, 3, -1, -2], ![3, 0, 1, -1]],
      ![![0, 1, 0, -1], ![3, 0, -1, 0], ![0, 3, 0, 0], ![6, 0, -1, 0]]],
    ![
      ![![-1, -2, 0, -2], ![0, -3, 0, 0], ![0, 0, -1, -1], ![0, 0, 0, -3]],
      ![![-1, -5, -1, 0], ![-1, -2, 0, 1], ![2, -2, -1, 0], ![0, -6, -1, -1]],
      ![![3, 0, -2, -1], ![-1, -1, -1, 0], ![2, 2, -1, 0], ![6, 0, -2, -1]],
      ![![-2, -1, -1, 1], ![-1, -1, 0, 1], ![2, -2, -2, -1], ![0, -2, -1, -1]]]]]
private def ix {e : Bool} (j : Line e) : Fin 4 := ⟨j.val,by
  have := j.isLt; cases e <;> dsimp [n] at this <;> omega⟩
private def ltag (e : Bool) (h : Fin 3) (j : Line e) := label (en e) h (ix j)
private def gamma (e : Bool) (h : Fin 3) (j : Line e) := mults (en e) h (ix j)
private def fw (e : Bool) (h : Fin 3) (j : Line e) := gen (forward (en e) h (ix j))
private def bw (e : Bool) (h : Fin 3) (j : Line e) := gen (reverse (en e) h (ix j))
private def delta (i : Fin 4) : V := Pi.single i 1
private lemma gen_single {A : Type*} [AddCommGroup A] (b : Fin 4 → A) (i : Fin 4) :
    gen b (delta i)=b i := by rw [gen_apply]; simp [delta,Pi.single_apply,ite_smul]
private lemma checkLin {A : Type*} [AddCommGroup A] {f g : V →ₗ[ℤ] A}
    (h : ∀ i, f (delta i) = g (delta i)) : f = g := by
  apply (Pi.basisFun ℤ (Fin 4)).ext; simpa only [Pi.basisFun_apply,delta] using h
private lemma composite (e : Bool) (h : Fin 3) (j : Line e) (x : V) :
    fw e h j (bw e h j x)=(n e:ℤ) • x := by
  have cert : (fw e h j).comp (bw e h j)=(n e:ℤ) • LinearMap.id := by
    apply checkLin; intro i; cases e <;> revert h j i <;> decide +kernel
  exact DFunLike.congr_fun cert x
private lemma fw_embed (e : Bool) (h : Fin 3) (j : Line e) (v : V) :
    embed h (fw e h j v)=gamma e h j*embed (ltag e h j) v := by
  rw [fw,gen_apply,map_sum,onBasis (ltag ..),Finset.mul_sum]; apply Finset.sum_congr rfl
  intro i _; rw [map_smul,mul_smul_comm]; congr 1
  apply QuaternionAlgebra.ext <;> cases e <;> revert h j i <;> decide +kernel
private def reduceCoords (e : Bool) (v : V) : W e := fun i => (v i:k e)
private def linMod (e : Bool) (b : Fin 4 → V) (x : W e) : W e :=
  ∑ i, x i • reduceCoords e (b i)
private lemma gen_mod (e : Bool) (b : Fin 4 → V) (x : V) :
    reduceCoords e (gen b x)=linMod e b (reduceCoords e x) := by
  funext j; simp [gen_apply,reduceCoords,linMod,Finset.sum_apply,zsmul_eq_mul]
private lemma divisible_iff (e : Bool) (h : Fin 3) (j : Line e) (x : V) :
    x ∈ lineKer e h j ↔ ∀ i, (n e:ℤ)∣bw e h j x i := by
  change defect e j (reduce e h x)=0 ↔ _
  simp_rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [modulo]
  change _ ↔ ∀ i, reduceCoords e (gen _ x) i=0; rw [gen_mod]
  have H (e : Bool) (h : Fin 3) (j : Line e) : ∀ v : W e,
      defect e j (fm e h v)=0 ↔ linMod e (reverse (en e) h (ix j)) v=0 := by
    cases e <;> fin_cases h <;> revert j <;> decide +kernel
  exact (H e h j (reduceCoords e x)).trans funext_iff
private lemma ontoKer (e : Bool) (h : Fin 3) (j : Line e) (x : V) :
    x ∈ lineKer e h j ↔ ∃ v, x=fw e h j v := by
  constructor
  · intro hx; choose v hv using (divisible_iff ..).mp hx
    have H : bw e h j x=(n e:ℤ) • v := funext hv
    have eq := composite e h j x; rw [H,map_smul] at eq
    have nz : (n e:ℤ)≠0 := by cases e <;> decide
    exact ⟨v,funext fun i => (mul_left_cancel₀ nz (congrFun eq i)).symm⟩
  · rintro ⟨v,rfl⟩; change defect e j (reduce e h (gen _ v))=0
    rw [modulo]; change defect e j (fm e h (reduceCoords e (gen _ v)))=_
    rw [gen_mod]; exact (by cases e <;> fin_cases h <;> revert j <;> decide +kernel :
      ∀ z : W e, defect e j (fm e h (linMod e (forward (en e) h (ix j)) z))=0) (reduceCoords e v)
/-- Equivalence to a representative by left multiplication with a nonzero rational quaternion. -/
public def equivalent (h t : Fin 3) (L : Submodule ℤ (Fin 4 → ℤ)) : Prop :=
  ∃ g : ℍ[ℚ,(-1:ℚ),(-23:ℚ)], g≠0 ∧ (embed h) '' (L : Set (Fin 4 → ℤ))=
    Set.range (fun v => g*embed t v)
private lemma represents (e : Bool) (h : Fin 3) (j : Line e) :
    equivalent h (ltag e h j) (lineKer e h j) := by
  have ne : (gamma e h j).re≠0 ∨ (gamma e h j).imI≠0 ∨
      (gamma e h j).imJ≠0 ∨ (gamma e h j).imK≠0 := by
    cases e <;> revert h j <;> decide +kernel
  refine ⟨gamma e h j,fun z => by rw [z] at ne; simp at ne,?_⟩
  ext z; constructor
  · rintro ⟨x,hx,rfl⟩; obtain ⟨v,rfl⟩ := (ontoKer ..).mp hx; exact ⟨v,(fw_embed ..).symm⟩
  · rintro ⟨v,rfl⟩; exact ⟨_,(ontoKer ..).mpr ⟨v,rfl⟩,fw_embed ..⟩


private def N (x : Q) : ℚ := x.re^2+x.imI^2+23*x.imJ^2+23*x.imK^2
private lemma nmul (x y : Q) : N (x*y)=N x*N y := by simp [N]; ring
private lemma npos {x : Q} (hx : x ≠ 0) : 0 < N x := by
  contrapose! hx; unfold N at hx; ext <;> change _=0 <;>
    nlinarith [sq_nonneg x.re,sq_nonneg x.imI,sq_nonneg x.imJ,sq_nonneg x.imK]
private def valN (v : V) : ℤ := v 0^2+v 0*v 2+v 1^2+v 1*v 3+6*(v 2^2+v 3^2)
private lemma nO (v : V) : N (embed 0 v)=(valN v:ℚ) := by
  simp [N,onBasis,basis,valN,Fin.sum_univ_four,zsmul_eq_mul]; ring
private def admiss (h : Fin 3) (v : V) : Prop :=
  if h=0 then True else if h=1 then 2∣v 0 ∧ 2∣v 3-v 1 else 3∣v 1-2*v 0 ∧ 3∣v 3-2*v 0-v 2
private instance decidAdmiss (h : Fin 3) (v : V) : Decidable (admiss h v) := by
  unfold admiss; infer_instance
private lemma adm (h : Fin 3) (v : V) : admiss h (toO h v) := by
  fin_cases h <;> simp [admiss,toO,gen_apply,inclCoef,Fin.sum_univ_four,zsmul_eq_mul]; omega
private def low (h : Fin 3) : ℤ := ![1,4,9] h
private def high (h : Fin 3) : ℤ := ![2,6,12] h
private def vw (h : Fin 3) (b : Bool) : V :=
  if b then ![![-1,-1,0,0],![0,-1,0,1],![-2,1,0,1]] h
  else ![![-1,0,0,0],![-1,0,0,0],![-2,1,1,1]] h
private lemma gap (h : Fin 3) (v : V) :
    N (embed h v)=0 ∨ N (embed h v)=low h ∨ (high h:ℚ)≤N (embed h v) := by
  rw [←embed_toO,nO]
  suffices G : valN (toO h v)=0 ∨ valN (toO h v)=low h ∨ high h≤valN (toO h v) by
    exact_mod_cast G
  let z := toO h v; have az := adm h v
  by_cases big : high h≤valN z
  · exact Or.inr (Or.inr big)
  have ub : valN z≤12 := le_trans (le_of_lt (lt_of_not_ge big))
    ((by decide +kernel : ∀ h, high h≤12) h)
  have E : 4*valN z=(2*z 0+z 2)^2+(2*z 1+z 3)^2+23*z 2^2+23*z 3^2 := by dsimp [valN]; ring
  have err (a b c d : ℤ) (ha : a^2+b^2+23*c^2+23*d^2≤48) :
      -7≤a ∧ a≤7 ∧ -1≤c ∧ c≤1 := by
    have hb := sq_nonneg b; have hd := sq_nonneg d; have hc := sq_nonneg c; have hp := sq_nonneg a
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith
  have H := err (2*z 0+z 2) (2*z 1+z 3) (z 2) (z 3) (by linarith)
  have H' := err (2*z 1+z 3) (2*z 0+z 2) (z 3) (z 2) (by linarith)
  have enc {j u : ℤ} (hj : -u≤j ∧ j≤u) (k : ℕ) (hk : (k:ℤ)=2*u+1) :
      ∃ i : Fin k, j=(i.val:ℤ)-u := by
    refine ⟨⟨(j+u).toNat,by omega⟩,?_⟩; change j=((j+u).toNat:ℤ)-u; omega
  obtain ⟨a,ha⟩ := enc (j:=z 0) (u:=4) (by omega) 9 rfl
  obtain ⟨b,hb⟩ := enc (j:=z 1) (u:=4) (by omega) 9 rfl
  obtain ⟨c,hc⟩ := enc (j:=z 2) (u:=1) (by omega) 3 rfl
  obtain ⟨d,hd⟩ := enc (j:=z 3) (u:=1) (by omega) 3 rfl
  let box (a b : Fin 9) (c d : Fin 3) : V := ![(a:ℤ)-4,(b:ℤ)-4,(c:ℤ)-1,(d:ℤ)-1]
  have ez : z=box a b c d := by funext i; fin_cases i <;> assumption
  have cert (h : Fin 3) : ∀ (a b : Fin 9) (c d : Fin 3), admiss h (box a b c d) →
      valN (box a b c d)=0 ∨ valN (box a b c d)=low h ∨ high h≤valN (box a b c d) := by
    fin_cases h <;> decide +kernel
  change admiss h z at az; change valN z=0 ∨ valN z=low h ∨ high h≤valN z
  rw [ez] at az ⊢; exact cert _ _ _ _ _ az
private def profile (s : Set Q) (a b : ℚ) : Prop :=
  (∃ x ∈ s, N x=a) ∧ (∃ x ∈ s, N x=b) ∧ ∀ x ∈ s, N x=0 ∨ N x=a ∨ b≤N x
private lemma minima (h : Fin 3) : profile (Set.range (embed h)) (low h) (high h) := by
  refine ⟨⟨_,⟨vw h false,rfl⟩,?_⟩,⟨_,⟨vw h true,rfl⟩,?_⟩,?_⟩
  · fin_cases h <;> decide +kernel
  · fin_cases h <;> decide +kernel
  · rintro x ⟨v,rfl⟩; exact gap ..
private lemma profile_scaled (g : Q) (ng : g ≠ 0) (h : Fin 3) :
    profile (Set.range fun v => g*embed h v) (N g*low h) (N g*high h) := by
  obtain ⟨⟨_,⟨x,rfl⟩,hx⟩,⟨_,⟨y,rfl⟩,hy⟩,_⟩ := minima h
  refine ⟨⟨_,⟨x,rfl⟩,by rw [nmul,hx]⟩,⟨_,⟨y,rfl⟩,by rw [nmul,hy]⟩,?_⟩
  rintro _ ⟨v,rfl⟩; rw [nmul]; rcases gap h v with hh|hh|hh
  · exact Or.inl (by rw [hh,mul_zero])
  · exact Or.inr (Or.inl (by rw [hh]))
  · exact Or.inr (Or.inr (mul_le_mul_of_nonneg_left hh (npos ng).le))
private lemma profile_unique {s : Set Q} {a b c d : ℚ} (h : profile s a b) (k : profile s c d)
    (ha : 0 < a) (hb : a < b) (hc : 0 < c) (hd : c < d) : a = c ∧ b = d := by
  obtain ⟨⟨u,hu,eu⟩,⟨w,hw,ew⟩,H⟩ := h; obtain ⟨⟨v,hv,ev⟩,⟨t,ht,et⟩,K⟩ := k
  have U := K u hu; have V := H v hv; have W := K w hw; have T := H t ht
  rw [eu] at U; rw [ev] at V; rw [ew] at W; rw [et] at T
  have ac : a=c := le_antisymm (by rcases V with h|h|h <;> linarith)
    (by rcases U with h|h|h <;> linarith)
  exact ⟨ac,le_antisymm (by rcases T with h|h|h <;> linarith) (by rcases W with h|h|h <;> linarith)⟩
private lemma unique_tag {h a b : Fin 3} {L : Submodule ℤ V} (ha : equivalent h a L)
    (hb : equivalent h b L) : a=b := by
  obtain ⟨g,ng,eg⟩ := ha; obtain ⟨f,nf,ef⟩ := hb
  have prof := profile_scaled g ng a; rw [←eg,ef] at prof
  have pos (j : Fin 3) : (0:ℚ)<low j ∧ (low j:ℚ)<high j := by fin_cases j <;> decide +kernel
  obtain ⟨e₁,e₂⟩ := profile_unique prof (profile_scaled f nf b) (mul_pos (npos ng) (pos a).1)
    (mul_lt_mul_of_pos_left (pos a).2 (npos ng)) (mul_pos (npos nf) (pos b).1)
    (mul_lt_mul_of_pos_left (pos b).2 (npos nf))
  have H : (low a:ℚ)*(high b:ℚ)=(low b:ℚ)*(high a:ℚ) := by
    apply mul_left_cancel₀ (npos ng).ne'; linear_combination (high b:ℚ)*e₁-(low b:ℚ)*e₂
  exact (by decide +kernel : ∀ a b, (low a:ℚ)*(high b:ℚ)=(low b:ℚ)*(high a:ℚ) → a=b) _ _ H


private def baseGen (h : Fin 3) : Q := ![0,basis 0 2,basis 0 2+basis 0 3] h
private def ind : Fin 3 → ℤ := ![1,2,3]
private noncomputable def gens (h : Fin 3) (a b : V) : Q := ind h • embed 0 a+baseGen h*embed 0 b
private def decA : Fin 3 → Fin 4 → V := ![
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![3, 0, 0, 0], ![0, 1, 0, 0]],
  ![![-1, 2, 2, 0], ![-1, 2, 2, 0], ![0, 0, 0, 0], ![-1, 1, 1, 0]]]
private def decB : Fin 3 → Fin 4 → V := ![
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
  ![![0, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, -2, 0, 0]],
  ![![-2, -4, 0, 0], ![-3, -3, 0, 0], ![1, 0, 0, 0], ![0, -3, 0, 0]]]
private def makeA : Fin 3 → Fin 4 → V := ![
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
  ![![1, 0, 0, 0], ![0, 2, 0, -1], ![0, 0, 2, 0], ![0, 0, 0, 1]],
  ![![3, -2, 0, -2], ![0, 1, 0, 0], ![0, 0, 3, -1], ![0, 0, 0, 1]]]
private def makeB : Fin 3 → Fin 4 → V := ![
  ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]],
  ![![0, 0, 1, 0], ![0, 1, 0, -1], ![-3, 0, 1, 0], ![0, 6, 0, -3]],
  ![![0, 0, 1, 0], ![-1, 1, 1, 0], ![-6, 2, 1, 4], ![-6, 6, 0, 4]]]
private lemma generators (h : Fin 3) (x : Q) : (∃ v, x=embed h v) ↔ ∃ a b, x=gens h a b := by
  have one (i : Fin 4) : basis h i=gens h (decA h i) (decB h i) := by
    apply QuaternionAlgebra.ext <;> revert h i <;> decide +kernel
  have two (i : Fin 4) : embed h (makeA h i)=ind h • basis 0 i := by
    clear one; apply QuaternionAlgebra.ext <;> revert h i <;> decide +kernel
  have three (i : Fin 4) : embed h (makeB h i)=baseGen h*basis 0 i := by
    clear one two; apply QuaternionAlgebra.ext <;> revert h i <;> decide +kernel
  constructor
  · rintro ⟨v,rfl⟩; use gen (decA h) v,gen (decB h) v
    simp only [gens,gen_apply,map_sum,map_smul,onBasis h,Finset.smul_sum,
      Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [one,gens,smul_add,smul_comm (v i) (ind h),mul_smul_comm]
  · rintro ⟨a,b,rfl⟩; use gen (makeA h) a+gen (makeB h) b
    simp only [gens,gen_apply,map_add,map_sum,map_smul,two,three,onBasis 0,
      Finset.smul_sum,Finset.mul_sum,mul_smul_comm,smul_comm (ind h)]

/-- Right subideals in lattice coordinates of the given index, grouped by rational ideal class. -/
public def neighbors (p : ℕ) (h t : Fin 3) := {L : Submodule ℤ (Fin 4 → ℤ) //
  L.toAddSubgroup.index=p^2 ∧
    (∀ v ∈ L, ∀ a : Fin 4 → ℤ, ∃ w ∈ L, embed h w=embed h v*embed 0 a) ∧ equivalent h t L}
private lemma stEquiv (h : Fin 3) (L : Submodule ℤ V) : stable h L ↔
    (∀ v ∈ L, ∀ a : V, ∃ w ∈ L, embed h w=embed h v*embed 0 a) := by
  refine ⟨fun H v hv a => ⟨_,H v hv a,mult ..⟩,?_⟩
  intro H v hv a; obtain ⟨w,hw,eq⟩ := H v hv a
  exact emb_inj h (eq.trans (mult ..).symm) ▸ hw
private noncomputable def fiber (e : Bool) (h t : Fin 3) :
    {j : Line e // ltag e h j=t} ≃ neighbors (n e) h t := by
  let f (j : {j : Line e // ltag e h j=t}) : neighbors (n e) h t :=
    ⟨lineKer e h j.val,indexKer ..,(stEquiv ..).mp (right_stable e h j.val),by
      have H := represents e h j.val; rwa [j.property] at H⟩
  apply Equiv.ofBijective f; constructor
  · intro i j H; exact Subtype.ext (lineKer_inj e h (congrArg Subtype.val H))
  · rintro ⟨L,hi,hs,hc⟩; obtain ⟨j,rfl⟩ := exhaustive e h L hi ((stEquiv ..).mpr hs)
    exact ⟨⟨j,unique_tag (represents ..) hc⟩,rfl⟩
private noncomputable def counts (e : Bool) (t h : Fin 3) := Nat.card (neighbors (n e) h t)
private def tab (e : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  if e then !![0,1,3;2,3,0;2,0,1] else !![1,1,0;2,1,3;0,1,0]
private lemma tables (e : Bool) (t h : Fin 3) : (counts e t h:ℤ)=tab e t h := by
  unfold counts; rw [←Nat.card_congr (fiber e h t),Nat.card_eq_fintype_card]
  cases e <;> fin_cases t <;> fin_cases h <;> decide +kernel

end TwentyThreeBrandt

open TwentyThreeBrandt Polynomial in
/-- **Two Brandt operators on three ideal classes at discriminant twenty-three.**
Let i and j anticommute and square to −1 and −23 in a rational quaternion algebra. Put
β=(1+j)/2 and take the order with basis 1, i, β, iβ. Start with the order and the two right
ideals generated respectively by 2 and β, and by 3 and (1+i)β. These are pairwise inequivalent
under left multiplication by a nonzero quaternion. Every right subideal of additive index
four or nine in any of the three belongs to exactly one of these classes.

Number the three ideals in the order just given. The index-four counting matrix is
$\begin{pmatrix}1&1&0\\2&1&3\\0&1&0\end{pmatrix}$ and the index-nine matrix is
$\begin{pmatrix}0&1&3\\2&3&0\\2&0&1\end{pmatrix}$; the entry in place $(r,c)$ counts the subideals
of the $c$-th ideal that are equivalent to the $r$-th. The matrices commute. Their characteristic
polynomials are (X−3)(X²+X−1) and (X−4)(X²−5).

Source: John Voight, *Quaternion Algebras*, [Example 17.6.3, pp. 278–279](https://jvoight.github.io/quat-book.pdf#page=298)
and Examples 41.1.2 and 41.1.11, pp. 750 and 752.
No exhaustion of the global class set is needed. -/
public theorem two_brandt_operators_on_three_ideal_classes_at_discriminant_twenty_three :
    let B (p : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := fun i j => Nat.card (neighbors p j i)
    (∀ h x, (∃ v, x=embed h v) ↔ ∃ u v, x=(![1,2,3] h:ℤ) • embed 0 u+
      (![0,⟨1/2,0,1/2,0⟩,⟨1/2,1/2,1/2,1/2⟩] h : ℍ[ℚ,(-1:ℚ),(-23:ℚ)])*embed 0 v) ∧
    (∀ h a b L, equivalent h a L → equivalent h b L → a=b) ∧
    (∀ p ∈ ({2,3} : Set ℕ), ∀ h (L : Submodule ℤ (Fin 4 → ℤ)), L.toAddSubgroup.index=p^2 →
      (∀ v ∈ L, ∀ a, ∃ w ∈ L, embed h w=embed h v*embed 0 a) → ∃! t, equivalent h t L) ∧
    B 2=!![1,1,0;2,1,3;0,1,0] ∧ B 3=!![0,1,3;2,3,0;2,0,1] ∧ B 2*B 3=B 3*B 2 ∧
    (B 2).charpoly=(X-3)*(X^2+X-1) ∧ (B 3).charpoly=(X-4)*(X^2-5) := by
  let B (p : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := fun i j => Nat.card (neighbors p j i)
  have h2 : B 2=tab false := Matrix.ext (tables false)
  have h3 : B 3=tab true := Matrix.ext (tables true)
  refine ⟨?_,fun _ _ _ _ => unique_tag,?_,h2,h3,?_,?_,?_⟩
  · intro h x; rw [generators]; fin_cases h <;> norm_num [gens,ind,baseGen,basis]
  · intro p hp h L hi hs
    obtain ⟨e,ep⟩ : ∃ e, p=n e := by rcases hp with h|h <;> first | exact ⟨false,h⟩ | exact ⟨true,h⟩
    subst p; obtain ⟨j,rfl⟩ := exhaustive e h L hi ((stEquiv ..).mpr hs)
    exact ⟨_,represents e h j,fun x hx => unique_tag hx (represents ..)⟩
  · change B 2*B 3=B 3*B 2; rw [h2,h3]; decide +kernel
  · change (B 2).charpoly=_; rw [h2]
    simp [tab,Matrix.charpoly,Matrix.det_fin_three,Matrix.charmatrix]; ring
  · change (B 3).charpoly=_; rw [h3]
    simp [tab,Matrix.charpoly,Matrix.det_fin_three,Matrix.charmatrix]; ring

end MetaMathlibExt
