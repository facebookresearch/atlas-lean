/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! # A pedestal under sign products of fixed-size randomized panels -/

@[expose] public section
namespace PanelBase
open Finset

/-- **A panel reads the signed mean of a parity after one common affine calibration.**
On a finite named panel, independent signs have mean product equal to the
product of their means. Add a constant floor after multiplying by a common
gain. The empty panel has empty product one. All parameters here are rational.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies random branches.
The calibrated sign panel is local. Defined here. -/
def signal {I : Type*} (b g : ℚ) (x : I → ℚ) (S : Finset I) : ℚ := b + g * (∏ i ∈ S, x i)

private theorem fill {I : Type*} [Fintype I] (C : Finset I) (t : Nat)
    (space : t + C.card ≤ Fintype.card I) : ∃ T : Finset I, T.card = t ∧ ∀ i ∈ C, i ∉ T := by
  classical
  have h : t ≤ (univ \ C).card := by rw [card_sdiff]; simp; omega
  obtain ⟨T,sub,eq⟩:=exists_subset_card_eq h
  exact ⟨T,eq,fun i m mt => (mem_sdiff.mp (sub mt)).2 m⟩

private theorem rectangle (b B g G x X u v w z U V W Z : ℚ)
    (ac : b + g * x * u * w = B + G * X * U * W)
    (ad : b + g * x * u * z = B + G * X * U * Z)
    (bc : b + g * x * v * w = B + G * X * V * W)
    (bd : b + g * x * v * z = B + G * X * V * Z)
    (neq : g * x * (u - v) * (w - z) ≠ 0) : B = b := by
  have cancel : ((b+g*x*u*w)-B)*((b+g*x*v*z)-B)=((b+g*x*u*z)-B)*((b+g*x*v*w)-B) := by
    rw [ac,bd,ad,bc]; ring
  apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right neq
  linear_combination -cancel

/-- **Four exchanged panel entries determine the pedestal without knowing the sign means.**
Take all k-element panels of a finite population with at least k plus two
members, where k is at least two. The two proposed models have positive
rational gains and strictly positive means. The reference population contains
two disjoint pairs, each with unequal means within that pair. The complete
fixed-size panels agree exactly when the floors agree and all means are scaled
by one positive factor, with the compensating kth power in the gain. Any one
extra named panel of a different cardinality then resolves scale as well.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The joint text supplies randomized
choices. The calibration fiber is local. Proved here. -/
theorem identify {I : Type*} [Fintype I] (t : Nat)
    (room : t + 4 ≤ Fintype.card I) (a b c d : I)
    (cross : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (x y : I → ℚ) (pos : ∀ i, 0 < x i ∧ 0 < y i) (pairs : x a ≠ x b ∧ x c ≠ x d)
    (f F g G : ℚ) (gp : 0 < g) (Gp : 0 < G) :
    let P := fun S => signal f g x S = signal F G y S
    ((∀ S : Finset I, S.card = t+2 → P S) ↔ F=f ∧ ∃ s : ℚ, 0<s ∧
      (∀ i, y i=s*x i) ∧ G*s^(t+2)=g) ∧
      (∀ S : Finset I, S.card ≠ t+2 → P S → (∀ T : Finset I, T.card = t+2 → P T) →
        F=f ∧ G=g ∧ y=x) := by
  classical
  intro P
  have coeff (s : ℚ) (h : ∀ i, y i=s*x i) (S : Finset I) :
      (∏ i ∈ S,y i) = s^S.card*(∏ i ∈ S,x i) := by simp [h,prod_mul_distrib]
  have scale (eq : ∀ S : Finset I, S.card=t+2 → P S) :
      F=f ∧ ∃ s : ℚ,0<s ∧ (∀ i, y i=s*x i) ∧ G*s^(t+2)=g := by
    let C : Finset I:={a,b,c,d}
    have small : C.card≤4 := by
      have h:=card_insert_le a {b,c,d}; have k:=card_insert_le b {c,d}
      have l:=card_le_two (a:=c) (b:=d)
      dsimp [C]; omega
    obtain ⟨T,card,avoid⟩:=fill C t (by omega)
    let A:=∏ i ∈ T,x i; let B:=∏ i ∈ T,y i
    have obs (i j : I) (mi : i ∈ C) (mj : j ∈ C) (ne : i≠j) :
        f+g*A*x i*x j=F+G*B*y i*y j := by
      have hi:=avoid i mi; have hj:=avoid j mj
      have im : i ∉ insert j T := by simp [ne,hi]
      have h:=eq (insert i (insert j T)) (by simp [ne,hi,hj,card])
      dsimp [P,signal] at h; simp only [prod_insert im,prod_insert hj] at h
      dsimp [A,B]; linear_combination h
    have source i (h : i=a ∨ i=b ∨ i=c ∨ i=d) : i ∈ C := by simpa [C] using h
    have ca:=source a (by simp); have cb:=source b (by simp); have cc:=source c (by simp)
    have cd:=source d (by simp); have Ap : 0<A := prod_pos (fun i _ => (pos i).1)
    have floor:=rectangle _ _ _ _ _ _ _ _ _ _ _ _ _ _ (obs a c ca cc cross.1)
      (obs a d ca cd cross.2.1) (obs b c cb cc cross.2.2.1) (obs b d cb cd cross.2.2.2)
      (mul_ne_zero (mul_ne_zero (mul_pos gp Ap).ne' (sub_ne_zero.mpr pairs.1))
        (sub_ne_zero.mpr pairs.2))
    subst F; let s:=y a/x a; have sp : 0<s := div_pos (pos a).2 (pos a).1
    have all i : y i=s*x i := by
      obtain ⟨U,uc,off⟩:=fill ({i,a} : Finset I) (t+1) (by have h:=card_le_two (a:=i) (b:=a); omega)
      have ratio j (jm : j ∈ ({i,a} : Finset I)) : g*(∏ k ∈ U,x k)*x j=G*(∏ k ∈ U,y k)*y j := by
        have no:=off j jm; have h:=eq (insert j U) (by simp [no,uc]); dsimp [P,signal] at h
        rw [prod_insert no,prod_insert no] at h; linear_combination h
      have hi:=ratio i (by simp); have ha:=ratio a (by simp)
      have ny:=(mul_pos Gp (prod_pos (s:=U) (fun k _ => (pos k).2))).ne'
      have rel : (G*(∏ k ∈ U,y k))*(y i*x a-y a*x i)=0 := by linear_combination x i*ha - x a*hi
      dsimp [s]; field_simp [(pos a).1.ne']; linear_combination (mul_eq_zero.mp rel).resolve_left ny
    obtain ⟨S,sc,_⟩:=fill (∅ : Finset I) (t+2) (by simp; omega)
    have h:=eq S sc; dsimp [P,signal] at h; rw [coeff s all S,sc] at h
    have nz:=(prod_pos (s:=S) (fun i _ => (pos i).1)).ne'
    refine ⟨rfl,s,sp,all,?_⟩; apply sub_eq_zero.mp; apply (mul_eq_zero.mp ?_).resolve_right nz
    linear_combination -h
  refine ⟨⟨scale,?_⟩,?_⟩
  · rintro ⟨rfl,s,_,h,q⟩ S sc; dsimp [P,signal]; rw [coeff s h,sc,←mul_assoc,q]
  · intro S diff h eq; obtain ⟨rfl,s,sp,all,gain⟩:=scale eq
    dsimp [P,signal] at h; rw [coeff s all,←mul_assoc] at h
    have c : G*s^S.card=g := mul_right_cancel₀ (prod_pos (fun i _ => (pos i).1) (s:=S)).ne'
      (add_left_cancel h).symm
    have same:=mul_left_cancel₀ Gp.ne' (c.trans gain.symm)
    have one : s=1 := by by_contra n; exact diff (pow_right_injective₀ sp n same)
    simp only [one,one_pow,mul_one] at gain; simp [one,gain,funext all]

/-- **One exceptional sign mean cannot separate its pedestal from its gain at a single level.**
All named bits except possibly one have the same strictly interior positive
mean. At one positive fixed panel size and any positive rational gain, every
larger rational gain gives a distinct pedestal with the same readings. The
ordinary mean stays fixed and the exceptional mean stays strictly between zero
and one; the statement includes the fully homogeneous population.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies independent random
branches. The exact exceptional fits are local. Proved here. -/
theorem exception {I : Type*} [DecidableEq I] (o : I) (k : Nat) (r v f g G : ℚ)
    (rp : 0 < r ∧ r < 1) (vp : 0 < v ∧ v < 1) (gp : 0 < g) (larger : g < G) :
    ∃ F V : ℚ, F ≠ f ∧ 0 < V ∧ V < 1 ∧ ∀ S : Finset I, S.card = k+1 →
      signal f g (fun i => if i=o then v else r) S=
        signal F G (fun i => if i=o then V else r) S := by
  let h:=g/G; have Gp : 0<G := gp.trans larger; have hp : 0<h := div_pos gp Gp
  have small : h<1 := (div_lt_one Gp).2 larger
  have mul : G*h=g := by dsimp [h]; field_simp
  let V:=h*v+(1-h)*r; let F:=f-(G-g)*r^(k+1)
  have posV : 0<V := add_pos (mul_pos hp vp.1) (mul_pos (by linarith) rp.1)
  have upper : V<1 := by
    have :=mul_lt_mul_of_pos_left vp.2 hp
    have :=mul_lt_mul_of_pos_left rp.2 (show 0<1-h by linarith)
    dsimp [V]; linarith
  refine ⟨F,V,?_,posV,upper,?_⟩
  · dsimp [F]; have :=mul_pos (sub_pos.mpr larger) (pow_pos rp.1 (k+1)); linarith
  · intro S sc; have form (v : ℚ) : (∏ i ∈ S,if i=o then v else r) =
        if o ∈ S then v*r^k else r^(k+1) := by
      have no (T : Finset I) (h : o ∉ T) : (∏ i ∈ T,if i=o then v else r)=r^T.card := by
        rw [←prod_const]; apply prod_congr rfl; intro i hi; simp [show i≠o by grind]
      by_cases m : o ∈ S
      · have rest:=no (S.erase o) (show o ∉ S.erase o by simp)
        simp only [m,ite_true]
        conv_lhs => rw [←insert_erase m,prod_insert (show o ∉ S.erase o by simp)]
        simp [rest,card_erase_of_mem m,sc]
      · simp [m,no S m,sc]
    dsimp [signal]; rw [form,form]; split_ifs <;> dsimp [F,V] <;> rw [pow_succ] <;>
      first | (linear_combination (r-v)*r^k*mul) | ring

/-- **A fixed-size sign panel identifies its floor exactly when two disjoint contrasts exist.**
The finite population has at least two members beyond the fixed panel size,
which is at least two. Its rational means are strictly between zero and one,
and the gain is positive. Consider *all* fits with positive rational gain and
means in that same open interval. Their common floor is forced exactly when
two disjoint pairs of members have unequal means within each pair. In the
exceptional case a single distinguished member suffices to contain all the
heterogeneity, including the possibility that all means agree.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies independent
branches. The exact contrast criterion is local. Proved here. -/
theorem diagnosis {I : Type*} [Fintype I] (t : Nat) (room : t + 4 ≤ Fintype.card I)
    (x : I → ℚ) (interior : ∀ i, 0 < x i ∧ x i < 1) (f g : ℚ) (gain : 0 < g) :
    (∀ (F G : ℚ) (y : I → ℚ), 0 < G → (∀ i, 0 < y i ∧ y i < 1) →
      (∀ S : Finset I, S.card=t+2 → signal f g x S=signal F G y S) → F=f) ↔
      ∃ a b c d : I, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ x a ≠ x b ∧ x c ≠ x d := by
  classical
  constructor
  · intro determined; by_contra fail
    have plain : ∃ o : I, ∃ r : ℚ, (0<r ∧ r<1) ∧ ∀ i, i≠o → x i=r := by
      obtain ⟨w,m,_⟩:=fill (∅ : Finset I) 1 (by simp; omega)
      obtain ⟨o,om⟩:=Finset.card_pos.mp (show 0<w.card by omega)
      by_cases single : ∀ i,x i=x o
      · exact ⟨o,x o,interior o,fun i _ => single i⟩
      push Not at single; obtain ⟨b,delta⟩:=single
      obtain ⟨T,tc,avoid⟩:=fill ({o,b} : Finset I) 2 (by have h:=card_le_two (a:=o) (b:=b); omega)
      obtain ⟨c,d,cd,rfl⟩:=Finset.card_eq_two.mp tc
      have oc:=avoid o (by simp); have bc:=avoid b (by simp)
      have flat i (io : i≠o) (ib : i≠b) : x i=x c := by
        by_contra ne; exact fail ⟨b,o,i,c,Ne.symm ib,by grind,Ne.symm io,by grind,delta,ne⟩
      by_cases e : x b=x c
      · refine ⟨o,x c,interior c,?_⟩; intro i io; by_cases h : i=b
        · simpa [h] using e
        · exact flat i io h
      have xo : x o=x c := by
        by_contra diff; apply fail; refine ⟨o,c,b,d,?_,?_,?_,cd,diff,?_⟩
        · exact fun h => delta (h ▸ rfl)
        · grind
        · grind
        · have eq:=flat d (by grind) (by grind); simpa [eq] using e
      refine ⟨b,x c,interior c,?_⟩; intro i h; by_cases eq : i=o
      · simpa [eq] using xo
      · exact flat i eq h
    obtain ⟨o,r,rp,h⟩:=plain
    have ref : x=(fun i => if i=o then x o else r) := by
      funext i; split_ifs with e
      · rw [e]
      · exact h i e
    obtain ⟨F,V,ne,up,vp,model⟩:=exception o (t+1) r (x o) f g (g+1) rp (interior o)
      gain (by linarith)
    apply ne; apply determined F (g+1) (fun i => if i=o then V else r) (by linarith)
    · intro i; split_ifs <;> tauto
    · intro S sc
      calc signal f g x S = signal f g (fun i => if i=o then x o else r) S :=
               congrArg (fun z => signal f g z S) ref
           _ = _ := model S sc
  · rintro ⟨a,b,c,d,ac,ad,bc,bd,u,v⟩ F G y gp yp all
    exact ((identify t room a b c d ⟨ac,ad,bc,bd⟩ x y (fun i => ⟨(interior i).1,(yp i).1⟩)
      ⟨u,v⟩ f F g G gain gp).1.mp all).1

end PanelBase
