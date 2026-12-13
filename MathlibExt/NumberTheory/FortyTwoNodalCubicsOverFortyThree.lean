/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SteinNodes
public instance prime43 : Fact (Nat.Prime 43) := ⟨by decide⟩
public abbrev K := ZMod 43
public abbrev R := Fin 42
public def r (i : R) : K := (i.val+1:ℕ)
public def onCurve (i : R) (x y : K) := y^2=(x-r i)^2*(x+2*r i)
public def smooth (i : R) (x y : K) := onCurve i x y ∧ (2*y≠0 ∨ 3*x^2-3*(r i)^2≠0)
public def coords (i : R) (t : K) : K×K := (t^2-2*r i,t*(t^2-3*r i))
public abbrev legal (i : R) (t : K) := t^2≠3*r i
public abbrev slopes (i : R) := Option {t:K // legal i t}
public abbrev points (i : R) := Option {p:K×K // smooth i p.1 p.2}
private lemma nonzero (i : R) : r i≠0 := (by decide +kernel : ∀ i:R,r i≠0) i
private lemma on (i : R) (t : K) : onCurve i (coords i t).1 (coords i t).2 := by
  unfold onCurve coords; dsimp; ring
private lemma xd (i : R) (x y : K) (h : smooth i x y) : x-r i≠0 := by
  intro e; have eq:=sub_eq_zero.mp e; subst x
  have z:y=0 := by simpa [onCurve] using h.1
  rcases h.2 with u|u <;> simp [z] at u
private lemma sm (i : R) (t : K) (h : legal i t) : smooth i (coords i t).1 (coords i t).2 := by
  refine ⟨on i t,?_⟩; by_cases ht:t=0
  · subst t; right; dsimp [coords]; ring_nf
    exact mul_ne_zero (pow_ne_zero _ (nonzero i)) (by decide)
  · left; dsimp [coords]; exact mul_ne_zero (by decide) (mul_ne_zero ht (sub_ne_zero.mpr h))
private lemma recover (i : R) (x y : K) (h : smooth i x y) : let t:=y/(x-r i)
legal i t ∧ coords i t=(x,y) := by
  have dx:=xd i x y h; have ec:=h.1; change y^2=(x-r i)^2*(x+2*r i) at ec
  have t2:(y/(x-r i))^2=x+2*r i := by rw [div_pow]; field_simp [dx]; linear_combination ec
  constructor
  · change (y/(x-r i))^2≠_; rw [t2]; intro e; apply dx; linear_combination e
  · unfold coords; rw [t2]; ext <;> dsimp
    · ring
    · field_simp [dx]; ring
public def equiv (i : R) : slopes i ≃ points i := Equiv.optionCongr {
  toFun:=fun ⟨t,h⟩ => ⟨coords i t,sm i t h⟩
  invFun:=fun ⟨⟨x,y⟩,h⟩ => ⟨y/(x-r i),(recover i x y h).1⟩
  left_inv:=by
    rintro ⟨t,h⟩; apply Subtype.ext
    change t*(t^2-3*r i)/(t^2-2*r i-r i)=t
    rw [show t^2-2*r i-r i=t^2-3*r i by ring, mul_div_cancel_right₀ _ (sub_ne_zero.mpr h)]
  right_inv:=by rintro ⟨⟨x,y⟩,h⟩; apply Subtype.ext; exact (recover i x y h).2 }
public abbrev T := Fin 44
public def inf : T := 43
public def encodeSlope (t : K) : T := ⟨t.val,by have := ZMod.val_lt t; omega⟩
public abbrev ok (i : R) (t : T) := t=inf ∨ legal i (t.val:K)
public def plus (i : R) (t u : T) : T := if t=inf then u else if u=inf then t else
  let x:K:=t.val; let y:K:=u.val
  if x+y=0 then inf else encodeSlope ((x*y+3*r i)/(x+y))
private def slopeMap (i : R) : slopes i ≃ {t:T // ok i t} where
  toFun
    | none => ⟨inf,Or.inl rfl⟩
    | some t => ⟨encodeSlope t.val,Or.inr (by simpa [encodeSlope] using t.2)⟩
  invFun := fun ⟨t,h⟩ => if e:t=inf then none else some ⟨(t.val:K),h.resolve_left e⟩
  left_inv := by
    rintro (_|⟨t,ht⟩)
    · rfl
    · have ne : encodeSlope t≠inf := by
        intro e; have v:=congrArg Fin.val e; change t.val=43 at v; have := ZMod.val_lt t; omega
      dsimp only; rw [dite_eq_right ne]; congr 1; apply Subtype.ext; exact ZMod.natCast_zmod_val t
  right_inv := by
    rintro ⟨t,ht⟩; by_cases h:t=inf
    · subst t; rfl
    · dsimp only; rw [dite_eq_right h]; apply Subtype.ext; apply Fin.ext
      change ((t.val:K).val)=t.val
      have lt:t.val<43 := by have hh:t.val≠43 := fun e => h (Fin.ext e); omega
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt]
public def size (i : R) := if ∃ t:K,t^2=3*r i then 42 else 44
public instance spos (i : R) : NeZero (size i) := ⟨by unfold size; split <;> decide⟩
private def lst0 : Array ℕ := #[43,5,20,11,9,28,33,18,19,22,1,30,40,37,27,7,39,26,14,31,2,8,0,
    35,41,12,29,17,4,36,16,
    6,3,13,42,21,24,25,10,15,34,32,23,38]
private def log0 : Array ℕ := #[22,10,20,32,28,1,31,15,21,4,38,3,25,33,18,39,30,27,7,8,2,35,9,
    42,36,37,17,14,5,26,11,
    19,41,6,40,23,29,13,43,16,12,24,34,0]
private def lst1 : Array ℕ := #[43,3,24,22,39,6,17,5,8,34,25,29,15,10,16,30,42,23,31,32,41,0,
    2,11,12,20,1,13,27,33,28,
    14,18,9,35,38,26,37,4,21,19,40]
private def log1 : Array ℕ := #[21,26,22,1,38,7,5,0,8,33,13,23,24,27,31,12,14,6,32,40,25,39,3,
    17,2,10,36,28,30,11,15,
    18,19,29,9,34,0,37,35,4,41,20,16,0]
private def lst2 : Array ℕ := #[43,6,36,33,2,8,1,39,14,24,18,21,5,27,13,34,15,17,31,32,20,0,
    23,11,12,26,28,9,30,16,38,
    22,25,19,29,4,42,35,41,10,7,37]
private def log2 : Array ℕ := #[21,6,4,0,35,12,1,40,5,27,39,23,24,14,8,16,29,17,10,33,20,11,
    31,22,9,32,25,13,26,34,28,
    18,19,3,15,37,2,41,30,7,0,38,36,0]
private def lst3 : Array ℕ := #[43,1,28,34,5,10,2,19,8,7,40,17,4,29,20,22,37,16,32,30,18,31,0,
    12,25,13,11,27,6,21,23,
    14,39,26,3,36,35,24,41,33,38,9,15,42]
private def log3 : Array ℕ := #[22,1,6,34,12,4,28,9,8,41,5,26,23,25,31,42,17,11,20,7,14,29,15,
    30,37,24,33,27,2,13,19,
    21,18,39,3,36,35,16,40,32,10,38,43,0]
private def lst4 : Array ℕ := #[43,1,8,36,13,2,20,16,17,40,37,24,5,32,34,10,14,22,39,25,28,0,
    15,18,4,21,29,33,9,11,38,
    19,6,3,26,27,23,41,30,7,35,42]
private def log4 : Array ℕ := #[21,1,5,33,24,12,32,39,2,28,15,29,0,4,16,22,7,8,23,31,6,25,17,
    36,11,19,34,35,20,26,38,
    0,13,27,14,40,3,10,30,18,9,37,41,0]
private def lst5 : Array ℕ := #[43,1,31,19,4,13,36,34,15,37,32,38,29,3,16,2,21,35,17,33,23,25,
    0,18,20,10,26,8,22,41,
    27,40,14,5,11,6,28,9,7,30,39,24,12,42]
private def log5 : Array ℕ := #[22,1,15,13,4,33,35,38,27,37,25,34,42,5,32,8,14,18,23,3,24,16,
    28,20,41,21,26,30,36,12,
    39,2,10,19,7,17,6,9,11,40,31,29,43,0]
private def lst6 : Array ℕ := #[43,7,5,19,39,12,1,25,33,2,23,29,11,15,37,22,9,16,17,13,40,0,3,
    30,26,27,34,21,6,28,32,
    14,20,41,10,18,42,31,4,24,38,36]
private def log6 : Array ℕ := #[21,6,9,22,38,2,28,1,0,16,34,12,5,19,31,13,17,18,35,3,32,27,15,
    10,39,7,24,25,29,11,23,
    37,30,8,26,0,41,14,40,4,20,33,36,0]
private def lst7 : Array ℕ := #[43,3,27,25,2,6,19,33,7,26,5,21,9,15,11,1,39,31,30,23,35,0,8,
    20,13,12,4,42,32,28,34,22,
    38,17,36,10,24,37,41,18,16,40]
private def log7 : Array ℕ := #[21,15,4,1,26,10,5,8,22,12,35,14,25,24,0,13,40,33,39,6,23,11,
    31,19,36,3,9,2,29,0,18,17,
    28,7,30,20,34,37,32,16,41,38,27,0]
private def lst8 : Array ℕ := #[43,2,40,22,37,7,38,23,27,28,30,39,12,19,42,25,14,33,26,32,9,8,
    0,35,34,11,17,10,29,18,
    1,24,31,4,13,15,16,20,5,36,6,21,3,41]
private def log8 : Array ℕ := #[22,30,1,42,33,38,40,5,21,20,27,25,12,34,16,35,36,26,29,13,37,
    41,3,7,31,15,18,8,9,28,
    10,32,19,17,24,23,39,4,6,11,2,43,14,0]
private def lst9 : Array ℕ := #[43,3,28,12,13,7,18,4,6,34,21,20,17,32,38,14,27,8,1,19,2,33,0,
    10,41,24,42,35,16,29,5,
    11,26,23,22,9,37,39,25,36,30,31,15,40]
private def log9 : Array ℕ := #[22,18,20,1,7,30,8,5,17,35,23,31,3,4,15,42,28,12,6,19,11,10,34,
    33,25,38,32,16,2,29,40,
    41,13,21,9,27,39,36,14,37,43,24,26,0]
private def lst10 : Array ℕ := #[43,3,7,14,12,39,22,16,2,25,10,28,1,9,5,6,20,19,8,13,26,32,0,
    11,17,30,35,24,23,37,38,
    34,42,15,33,18,41,27,21,4,31,29,36,40]
private def log10 : Array ℕ := #[22,12,8,1,39,14,15,2,18,13,10,23,4,19,3,33,7,24,35,17,16,38,
    6,28,27,9,20,37,11,41,25,
    40,21,34,31,26,42,29,30,5,43,36,32,0]
private def lst11 : Array ℕ := #[43,1,40,5,14,32,19,35,39,18,30,16,41,9,26,23,15,22,10,12,7,0,
    36,31,33,21,28,20,17,34,
    2,27,13,25,4,8,24,11,29,38,3,42]
private def log11 : Array ℕ := #[21,1,30,40,34,3,0,20,35,13,18,37,19,32,4,16,11,28,9,6,27,25,
    17,15,36,33,14,31,26,38,
    10,23,5,24,29,7,22,0,39,8,2,12,41,0]
private def lst12 : Array ℕ := #[43,1,20,11,40,25,19,33,35,14,15,41,6,31,21,34,7,38,13,16,26,
    4,0,39,17,27,30,5,36,9,22,
    12,37,2,28,29,8,10,24,18,3,32,23,42]
private def log12 : Array ℕ := #[22,1,33,40,21,27,12,16,36,29,37,3,31,18,9,10,19,24,39,6,2,14,
    30,42,38,5,20,25,34,35,
    26,13,41,7,15,8,28,32,17,23,4,11,43,0]
private def lst13 : Array ℕ := #[43,2,33,8,23,19,12,17,4,37,14,42,40,7,11,38,18,34,15,27,30,
    22,0,21,13,16,28,9,25,5,32,
    36,3,1,29,6,39,26,31,24,20,35,10,41]
private def log13 : Array ℕ := #[22,33,1,32,8,29,35,13,3,27,42,14,6,24,10,18,25,7,16,5,40,23,
    21,4,39,28,37,19,26,34,20,
    38,30,2,17,41,31,9,15,36,12,43,11,0]
private def lst14 : Array ℕ := #[43,1,23,10,5,37,18,35,7,28,4,27,21,3,12,11,19,29,34,17,13,41,
    0,2,30,26,9,14,24,32,31,
    40,22,16,39,15,36,8,25,6,38,33,20,42]
private def log14 : Array ℕ := #[22,1,23,13,10,4,39,8,37,26,3,15,14,20,27,35,33,19,6,16,42,12,
    32,2,28,38,25,11,9,17,24,
    30,29,41,18,7,36,5,40,34,31,21,43,0]
private def lst15 : Array ℕ := #[43,1,3,2,31,28,13,32,35,25,21,9,10,17,6,20,36,29,4,19,27,38,
    0,5,16,24,39,14,7,23,37,
    26,33,34,22,18,8,11,30,15,12,41,40,42]
private def log15 : Array ℕ := #[22,1,3,2,18,23,14,28,36,11,12,37,40,6,27,39,24,13,35,19,15,
    10,34,29,25,9,31,20,5,17,
    38,4,7,32,33,8,16,30,21,26,42,41,43,0]
private def lst16 : Array ℕ := #[43,2,3,20,10,31,36,27,14,13,8,11,42,6,24,22,38,15,25,34,26,
    39,0,4,17,9,18,28,5,21,19,
    37,1,32,35,30,29,16,7,12,33,23,40,41]
private def log16 : Array ℕ := #[22,32,1,2,23,28,13,38,10,25,4,11,39,9,8,17,37,24,26,30,3,29,
    15,41,14,18,20,7,27,36,35,
    5,33,40,19,34,6,31,16,21,42,43,12,0]
private def lst17 : Array ℕ := #[43,1,6,27,29,30,36,28,31,4,3,25,8,26,38,20,24,10,41,34,32,0,
    11,9,2,33,19,23,5,17,35,
    18,40,39,12,15,7,13,14,16,37,42]
private def log17 : Array ℕ := #[21,1,24,10,9,28,2,36,12,23,17,22,34,37,38,35,39,29,31,26,15,
    0,0,27,16,11,13,3,7,4,5,8,
    20,25,19,30,6,40,14,33,32,18,41,0]
private def lst18 : Array ℕ := #[43,2,26,30,5,28,31,1,34,19,25,39,40,35,29,37,21,23,11,16,36,
    0,7,27,32,20,22,6,14,8,3,
    4,18,24,9,42,12,15,38,13,17,41]
private def log18 : Array ℕ := #[21,7,1,30,31,4,27,22,29,34,0,18,36,39,28,37,19,40,32,9,25,16,
    26,17,33,10,2,23,5,14,3,
    6,24,0,8,13,20,15,38,11,12,41,35,0]
private def lst19 : Array ℕ := #[43,1,9,37,15,2,35,11,31,23,16,7,3,5,18,29,13,39,10,22,26,0,
    17,21,33,4,30,14,25,38,40,
    36,27,20,12,32,8,41,28,6,34,42]
private def log19 : Array ℕ := #[21,1,5,12,25,13,39,11,36,2,18,7,34,16,27,4,10,22,14,0,33,23,
    19,9,0,28,20,32,38,15,26,
    8,35,24,40,6,31,3,29,17,30,37,41,0]
private def lst20 : Array ℕ := #[43,2,6,4,19,13,26,21,27,7,42,18,20,34,12,40,29,15,8,38,11,33,
    0,10,32,5,35,28,14,3,31,
    9,23,25,1,36,16,22,17,30,24,39,37,41]
private def log20 : Array ℕ := #[22,34,1,29,3,25,2,9,18,31,23,20,14,5,28,17,36,38,11,4,12,7,
    37,32,40,33,6,8,27,16,39,
    30,24,21,13,26,35,42,19,41,15,43,10,0]
private def lst21 : Array ℕ := #[43,3,34,15,42,10,14,19,31,11,4,5,37,27,35,26,2,23,30,36,21,0,
    22,7,13,20,41,17,8,16,6,
    38,39,32,12,24,29,33,1,28,9,40]
private def log21 : Array ℕ := #[21,38,16,1,10,11,30,23,28,40,5,9,34,24,6,3,29,27,0,7,25,20,
    22,17,35,0,15,13,39,36,18,
    8,33,37,2,14,19,12,31,32,41,26,4,0]
private def lst22 : Array ℕ := #[43,1,35,22,32,20,37,39,7,31,30,24,2,38,27,28,33,3,18,34,14,
    17,0,26,29,9,25,40,10,15,
    16,5,41,19,13,12,36,4,6,23,11,21,8,42]
private def log22 : Array ℕ := #[22,1,12,17,37,31,38,8,42,25,28,40,35,34,20,29,30,21,18,33,5,
    41,3,39,11,26,23,14,15,24,
    10,9,4,16,19,2,36,6,13,7,27,32,43,0]
private def lst23 : Array ℕ := #[43,2,19,38,8,26,29,25,30,31,21,33,15,6,32,4,42,27,34,23,3,7,
    0,36,40,20,9,16,1,39,11,
    37,28,10,22,12,13,18,14,17,35,5,24,41]
private def log23 : Array ℕ := #[22,28,1,20,15,41,13,21,4,26,33,30,35,36,38,12,27,39,37,2,25,
    10,34,19,42,7,5,17,32,6,8,
    9,14,11,18,40,23,31,3,29,24,43,16,0]
private def lst24 : Array ℕ := #[43,1,38,4,33,31,6,30,2,40,7,21,20,25,27,19,9,17,29,35,15,11,
    0,32,28,8,14,26,34,24,16,
    18,23,22,36,3,41,13,37,12,10,39,5,42]
private def log24 : Array ℕ := #[22,1,8,35,3,42,6,10,25,16,40,21,39,37,26,20,30,17,31,15,12,
    11,33,32,29,13,27,14,24,18,
    7,5,23,4,28,19,34,38,2,41,9,36,43,0]
private def lst25 : Array ℕ := #[43,5,6,2,31,22,42,29,23,33,3,17,25,34,24,35,16,28,4,30,36,0,
    7,13,39,15,27,8,19,9,18,
    26,40,10,20,14,1,21,12,41,37,38]
private def log25 : Array ℕ := #[21,36,3,10,18,1,2,22,27,29,33,0,38,23,35,25,16,11,30,28,34,
    37,5,8,14,12,31,26,17,7,19,
    4,0,9,13,15,20,40,41,24,32,39,6,0]
private def lst26 : Array ℕ := #[43,5,2,13,32,10,3,12,26,29,37,35,15,25,4,16,22,23,7,24,1,0,
    42,19,36,20,21,27,39,18,28,
    8,6,14,17,31,40,33,11,30,41,38]
private def log26 : Array ℕ := #[21,20,2,6,14,1,32,18,31,0,5,38,7,3,33,12,15,34,29,23,25,26,
    16,17,19,13,8,27,30,9,39,
    35,4,37,0,11,24,10,41,28,36,40,22,0]
private def lst27 : Array ℕ := #[43,11,23,39,18,29,9,7,40,1,33,17,2,28,31,5,6,24,21,30,8,0,35,
    13,22,19,37,38,12,15,41,
    26,10,42,3,36,34,14,25,4,20,32]
private def log27 : Array ℕ := #[21,9,12,34,39,15,16,7,20,6,32,1,28,23,37,29,0,11,4,25,40,18,
    24,2,17,38,31,0,13,5,19,
    14,41,10,36,22,35,26,27,3,8,30,33,0]
private def lst28 : Array ℕ := #[43,2,12,11,15,17,29,13,19,8,6,7,16,9,33,40,5,20,39,25,21,0,
    22,18,4,23,38,3,10,34,27,
    36,37,35,24,30,14,26,28,32,31,41]
private def log28 : Array ℕ := #[21,0,1,27,24,16,10,11,9,13,28,3,2,7,36,4,12,5,23,8,17,20,22,
    25,34,19,37,30,38,6,35,40,
    39,14,29,33,31,32,26,18,15,41,0,0]
private def lst29 : Array ℕ := #[43,3,38,27,10,39,8,26,31,37,19,36,15,29,23,21,1,34,11,18,13,
    0,30,25,32,9,42,22,20,14,
    28,7,24,6,12,17,35,4,33,16,5,40]
private def log29 : Array ℕ := #[21,16,0,1,37,40,33,31,6,25,4,18,34,20,29,12,39,35,19,10,28,
    15,27,14,32,23,7,3,30,13,
    22,8,24,38,17,36,11,9,2,5,41,0,26,0]
private def lst30 : Array ℕ := #[43,1,4,28,19,40,41,38,21,13,26,6,8,16,14,10,25,31,20,32,9,36,
    0,7,34,11,23,12,18,33,29,
    27,35,37,17,30,22,5,2,3,24,15,39,42]
private def log30 : Array ℕ := #[22,1,38,39,2,37,11,23,12,20,15,25,27,9,14,41,13,34,28,4,18,8,
    36,26,40,16,10,31,3,30,
    35,17,19,29,24,32,21,33,7,42,5,6,43,0]
private def lst31 : Array ℕ := #[43,1,27,9,32,13,17,23,39,41,35,12,5,24,22,7,29,40,18,6,33,0,
    10,37,25,3,14,36,21,19,38,
    31,8,2,4,20,26,30,11,34,16,42]
private def log31 : Array ℕ := #[21,1,33,25,34,12,19,15,32,3,22,38,11,5,26,0,40,6,18,29,35,28,
    14,7,13,24,36,2,0,16,37,
    31,4,20,39,10,27,23,30,8,17,9,41,0]
private def lst32 : Array ℕ := #[43,3,18,38,1,4,22,41,7,12,9,32,24,35,28,17,29,30,37,16,10,0,
    33,27,6,13,14,26,15,8,19,
    11,34,31,36,2,21,39,42,5,25,40]
private def log32 : Array ℕ := #[21,4,35,1,5,39,24,8,29,10,20,31,9,25,26,28,19,15,2,30,0,36,6,
    0,12,40,27,23,14,16,17,
    33,11,22,32,13,34,18,3,37,41,7,38,0]
private def lst33 : Array ℕ := #[43,6,33,11,20,35,16,9,19,31,38,29,30,15,3,42,2,25,22,36,26,0,
    17,7,21,18,41,1,40,28,13,
    14,5,12,24,34,27,8,23,32,10,37]
private def log33 : Array ℕ := #[21,27,16,14,0,32,1,23,37,7,40,3,33,30,31,13,6,22,25,8,4,24,
    18,38,34,17,20,36,29,11,12,
    9,39,2,35,5,19,41,10,0,28,26,15,0]
private def lst34 : Array ℕ := #[43,2,38,40,30,28,24,34,6,20,32,29,33,27,4,26,1,7,18,35,21,12,
    0,31,22,8,25,36,42,17,39,
    16,10,14,11,23,37,9,19,15,13,3,5,41]
private def log34 : Array ℕ := #[22,16,1,41,14,42,8,17,25,37,32,34,21,40,33,39,31,29,18,38,9,
    20,24,35,6,26,15,13,5,11,
    4,23,10,12,7,19,27,36,2,30,3,43,28,0]
private def lst35 : Array ℕ := #[43,1,33,13,24,7,9,16,25,20,2,8,32,29,6,4,31,3,17,38,28,21,0,
    22,15,5,26,40,12,39,37,14,
    11,35,41,23,18,27,34,36,19,30,10,42]
private def log35 : Array ℕ := #[22,1,10,17,15,25,14,5,11,6,42,32,28,3,31,24,7,18,36,40,9,21,
    23,35,4,8,26,37,20,13,41,
    16,12,2,38,33,39,30,19,29,27,34,43,0]
private def lst36 : Array ℕ := #[43,1,13,15,24,14,37,22,17,31,34,41,20,39,36,40,32,33,27,8,18,
    0,25,35,16,10,11,3,7,4,
    23,2,9,12,26,21,6,29,19,28,30,42]
private def log36 : Array ℕ := #[21,1,31,27,29,0,36,28,19,32,25,26,33,2,5,3,24,8,20,38,12,35,
    7,30,4,22,34,18,39,37,40,
    9,16,17,10,23,14,6,0,13,15,11,41,0]
private def lst37 : Array ℕ := #[43,2,8,13,38,37,39,33,42,26,9,12,16,32,28,20,7,19,40,21,18,
    29,0,14,25,22,3,24,36,23,
    15,11,27,31,34,17,1,10,4,6,5,30,35,41]
private def log37 : Array ℕ := #[22,36,1,26,38,40,39,16,2,10,37,31,11,3,23,30,12,35,20,17,15,
    19,25,29,27,24,9,32,14,21,
    41,33,13,7,34,42,28,5,4,6,18,43,8,0]
private def lst38 : Array ℕ := #[43,4,22,36,42,9,25,6,27,35,11,5,20,10,2,28,30,31,29,24,3,0,
    40,19,14,12,13,15,41,33,23,
    38,32,8,16,37,18,34,1,7,21,39]
private def log38 : Array ℕ := #[21,38,14,20,1,11,7,39,33,5,13,10,25,26,24,27,34,0,36,23,12,
    40,2,30,19,6,0,8,15,18,16,
    17,32,29,37,9,3,35,31,41,22,28,4,0]
private def lst39 : Array ℕ := #[43,5,36,22,34,35,2,37,39,14,10,40,31,16,30,20,26,15,42,18,11,
    19,0,24,32,25,1,28,17,23,
    13,27,12,3,33,29,4,6,41,8,9,21,7,38]
private def log39 : Array ℕ := #[22,26,6,33,36,1,37,42,39,40,10,20,32,30,9,17,13,28,19,21,15,
    41,3,29,23,25,16,31,27,35,
    14,12,24,34,4,5,2,7,43,8,11,38,18,0]
private def lst40 : Array ℕ := #[43,1,19,20,15,14,12,17,3,10,16,36,38,35,2,13,22,25,9,39,32,6,
    0,37,11,4,34,18,21,30,41,
    8,5,7,27,33,40,26,31,29,28,23,24,42]
private def log40 : Array ℕ := #[22,1,14,8,25,32,21,33,31,18,9,24,6,15,5,4,10,7,27,2,3,28,16,
    41,42,17,37,34,40,39,29,
    38,20,35,26,13,11,23,12,19,36,30,43,0]
private def lst41 : Array ℕ := #[43,2,11,18,21,26,34,3,35,39,27,24,10,5,1,14,15,37,36,12,23,0,
    20,31,7,6,28,29,42,38,33,
    19,16,4,8,40,9,17,22,25,32,41]
private def log41 : Array ℕ := #[21,14,1,7,33,13,25,24,34,36,12,2,19,0,15,16,32,37,3,31,22,4,
    38,20,11,39,5,10,26,27,0,
    23,40,30,6,8,18,17,29,9,35,41,28,0]
public def pt (i : R) (j : Fin (size i)) : T := Fin.ofNat 44 (((#[lst0,lst1,lst2,lst3,lst4,lst5,
    lst6,lst7,lst8,lst9,lst10,lst11,lst12,lst13,lst14,lst15,
    lst16,lst17,lst18,lst19,lst20,lst21,lst22,lst23,lst24,lst25,lst26,lst27,lst28,lst29,
    lst30,lst31,lst32,lst33,lst34,lst35,lst36,lst37,lst38,lst39,lst40,lst41]: Array
      (Array ℕ))[i.val]!).getD j.val 0)
private def phase (i : R) (t : T) : Fin (size i) := Fin.ofNat _ (((#[log0,log1,log2,log3,log4,
    log5,log6,log7,log8,log9,log10,log11,log12,log13,log14,log15,
    log16,log17,log18,log19,log20,log21,log22,log23,log24,log25,log26,log27,log28,log29,
    log30,log31,log32,log33,log34,log35,log36,log37,log38,log39,log40,log41]: Array
      (Array ℕ))[i.val]!).getD t.val 0)
private def bij (i : R) : Fin (size i) ≃ {t:T // ok i t} where
  toFun:=fun j => ⟨pt i j,(by decide +kernel : ∀ i:R,∀ j:Fin (size i),ok i (pt i j)) i j⟩
  invFun:=fun t => phase i t.val
  left_inv:=fun j => (by decide +kernel : ∀ i:R,∀ j:Fin (size i),phase i (pt i j)=j) i j
  right_inv:=fun ⟨t,h⟩ => Subtype.ext ((by decide +kernel : ∀ (i:R) (t:T),ok i t → pt i
    (phase i t)=t) i t h)
private def closed (i : R) := (List.finRange (size i)).all fun j => (List.finRange
    (size i)).all fun k =>
  decide (plus i (pt i j) (pt i k)=pt i (j+k))
private lemma law0 : closed 0=true := by decide +kernel
private lemma law1 : closed 1=true := by decide +kernel
private lemma law2 : closed 2=true := by decide +kernel
private lemma law3 : closed 3=true := by decide +kernel
private lemma law4 : closed 4=true := by decide +kernel
private lemma law5 : closed 5=true := by decide +kernel
private lemma law6 : closed 6=true := by decide +kernel
private lemma law7 : closed 7=true := by decide +kernel
private lemma law8 : closed 8=true := by decide +kernel
private lemma law9 : closed 9=true := by decide +kernel
private lemma law10 : closed 10=true := by decide +kernel
private lemma law11 : closed 11=true := by decide +kernel
private lemma law12 : closed 12=true := by decide +kernel
private lemma law13 : closed 13=true := by decide +kernel
private lemma law14 : closed 14=true := by decide +kernel
private lemma law15 : closed 15=true := by decide +kernel
private lemma law16 : closed 16=true := by decide +kernel
private lemma law17 : closed 17=true := by decide +kernel
private lemma law18 : closed 18=true := by decide +kernel
private lemma law19 : closed 19=true := by decide +kernel
private lemma law20 : closed 20=true := by decide +kernel
private lemma law21 : closed 21=true := by decide +kernel
private lemma law22 : closed 22=true := by decide +kernel
private lemma law23 : closed 23=true := by decide +kernel
private lemma law24 : closed 24=true := by decide +kernel
private lemma law25 : closed 25=true := by decide +kernel
private lemma law26 : closed 26=true := by decide +kernel
private lemma law27 : closed 27=true := by decide +kernel
private lemma law28 : closed 28=true := by decide +kernel
private lemma law29 : closed 29=true := by decide +kernel
private lemma law30 : closed 30=true := by decide +kernel
private lemma law31 : closed 31=true := by decide +kernel
private lemma law32 : closed 32=true := by decide +kernel
private lemma law33 : closed 33=true := by decide +kernel
private lemma law34 : closed 34=true := by decide +kernel
private lemma law35 : closed 35=true := by decide +kernel
private lemma law36 : closed 36=true := by decide +kernel
private lemma law37 : closed 37=true := by decide +kernel
private lemma law38 : closed 38=true := by decide +kernel
private lemma law39 : closed 39=true := by decide +kernel
private lemma law40 : closed 40=true := by decide +kernel
private lemma law41 : closed 41=true := by decide +kernel
private lemma law (i : R) (j k : Fin (size i)) : plus i (pt i j) (pt i k)=pt i (j+k) := by
  have h:closed i=true := by
    fin_cases i
    · exact law0
    · exact law1
    · exact law2
    · exact law3
    · exact law4
    · exact law5
    · exact law6
    · exact law7
    · exact law8
    · exact law9
    · exact law10
    · exact law11
    · exact law12
    · exact law13
    · exact law14
    · exact law15
    · exact law16
    · exact law17
    · exact law18
    · exact law19
    · exact law20
    · exact law21
    · exact law22
    · exact law23
    · exact law24
    · exact law25
    · exact law26
    · exact law27
    · exact law28
    · exact law29
    · exact law30
    · exact law31
    · exact law32
    · exact law33
    · exact law34
    · exact law35
    · exact law36
    · exact law37
    · exact law38
    · exact law39
    · exact law40
    · exact law41
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h j (List.mem_finRange
    _)) k (List.mem_finRange _))
public def chord (i : R) (t u v : K) := t*u+t*v+u*v+3*r i=0
private lemma signed (i : R) (t u : K)
    (h : t + u ≠ 0) : chord i t u (-((t * u + 3 * r i) / (t + u))) := by
  unfold chord; field_simp; ring
public def periodAt (i : R) (t : T) := size i/(size i).gcd (phase i t).val
public def expected (i : R) (n : ℕ) := if n∣size i then n.totient else 0
private lemma lineSection (i : R) (t u x : K) (h : t + u ≠ 0) :
    let v:= -((t*u+3*r i)/(t+u)); let m:=t+u+v; let b:=t*u*v+2*r i*m
    (coords i x).2-m*(coords i x).1-b=(x-t)*(x-u)*(x-v) := by
  dsimp only [coords]; have e:=signed i t u h; unfold chord at e
  linear_combination -x*e
private lemma actualOrder (i : R) (j : Fin (size i)) (n : ℕ) :
    pt i (n • j)=pt i 0 ↔ periodAt i (pt i j)∣n := by
  have inj : Function.Injective (pt i) := fun a b h => (bij i).injective (Subtype.ext h)
  rw [inj.eq_iff]; have e:phase i (pt i j)=j := (bij i).left_inv j
  let h:=ZMod.finEquiv (size i)
  have z : h j=(j.val:ZMod (size i)) := by
    have forN (m:ℕ) [NeZero m] (t:Fin m) : ZMod.finEquiv m t=(t.val:ZMod m) := by
      cases m with
      | zero => exact False.elim (NeZero.ne 0 rfl)
      | succ m => apply Fin.ext; change t.val=t.val%(m+1); exact (Nat.mod_eq_of_lt t.isLt).symm
    exact forN _ j
  rw [periodAt,e,←ZMod.addOrderOf_coe j.val (NeZero.ne _),←z]
  rw [addOrderOf_dvd_iff_nsmul_eq_zero,←map_nsmul,←h.map_zero,h.injective.eq_iff]
end SteinNodes
open SteinNodes

/-- **Smooth group orders on forty-two nodal cubics over the field of forty-three elements.**
For every nonzero $r\in\mathbb F_{43}$ the cubic $y^2=(x-r)^2(x+2r)$ has just one
singular affine point, $(r,0)$. The smooth points correspond to infinity and to slopes
$t$ with $t^2\ne 3r$, via $(t^2-2r,t(t^2-3r))$. The group law on slopes is
$(tu+3r)/(t+u)$ if $t+u\ne0$ and infinity otherwise, with infinity as identity. The
21 split cubics give cyclic groups of order 42; the other 21 give cyclic groups of order
44. For each divisor $n$ of the group order there are $\varphi(n)$ elements of order $n$.
This describes the smooth group after the singular point is removed.

Source: The underlying problem is posed as an exercise in William Stein,
*Elementary Number Theory: Primes, Congruences, and Secrets*,
[Exercise 6.1, p. 146](https://wstein.org/ent/ent.pdf#page=153). -/
public theorem
    smooth_group_orders_on_forty_two_nodal_cubics_over_the_field_of_forty_three_elements :
    (∀ (i:R) (x y:K),onCurve i x y → (¬smooth i x y ↔ x=r i ∧ y=0)) ∧
    (∀ i:R,Nonempty (Fin (size i) ≃ points i)) ∧
    (∀ (i:R) (j k:Fin (size i)),plus i (pt i j) (pt i k)=pt i (j+k)) ∧
    (∀ (i:R) (t u:K),t+u≠0 → chord i t u (-((t*u+3*r i)/(t+u)))) ∧
    (∀ (i:R) (t u x:K),t+u≠0 → let v:= -((t*u+3*r i)/(t+u)); let m:=t+u+v
      (coords i x).2-m*(coords i x).1-(t*u*v+2*r i*m)=(x-t)*(x-u)*(x-v)) ∧
    (∀ (i:R) (j:Fin (size i)) (n:ℕ),pt i (n • j)=pt i 0 ↔ periodAt i (pt i j)∣n) ∧
    (Finset.univ.filter fun i:R => size i=42).card=21 ∧ (Finset.univ.filter fun i:R => size
      i=44).card=21 ∧
    ∀ (i:R) (n:Fin 45),((List.finRange (size i)).filter fun j => decide (periodAt i
      (pt i j)=n.val)).length=expected i n.val := by
  refine ⟨?_,fun i => ⟨(bij i).trans ((slopeMap i).symm.trans (equiv i))⟩,law,signed,
    lineSection,actualOrder,by decide +kernel,by decide +kernel,?_⟩
  · intro i x y h; constructor
    · intro ne; by_contra! notBoth
      apply ne; refine ⟨h,?_⟩; by_contra! z
      have hy : y=0 := (mul_eq_zero.mp z.1).resolve_left (by decide)
      have eq : (x-r i)^2*(x+2*r i)=0 := by rw [←h,hy]; decide
      rcases mul_eq_zero.mp eq with l|r'
      · exact notBoth (sub_eq_zero.mp (eq_zero_of_pow_eq_zero l)) hy
      · have ex:x= -2*r i := by linear_combination r'
        have zz:=z.2; rw [ex] at zz; have e:9*(r i)^2=0 := by linear_combination zz
        exact (mul_ne_zero (by decide : (9:K)≠0) (pow_ne_zero _ (nonzero i))) e
    · rintro ⟨rfl,rfl⟩; simp [smooth]
  · intro i n
    exact (by decide +kernel : ∀ (i:R) (n:Fin 45),((List.finRange (size i)).filter fun j =>
      decide (periodAt i (pt i j)=n.val)).length=expected i n.val) i n
end MetaMathlibExt
