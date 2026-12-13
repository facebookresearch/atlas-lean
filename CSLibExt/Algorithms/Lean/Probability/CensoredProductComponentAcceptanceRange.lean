/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Acceptance probabilities behind separate censored marginals -/

@[expose] public section
namespace AcceptedProduct
open Finset

/-- **An accepted pair has product weight divided by the common acceptance mass.**
The left and right labels are drawn independently. A known Boolean mask
specifies which pairs are retained. For normalized laws the denominator is
the sum of the two-label products on all allowed pairs. A rejected pair has
zero reported mass. The register is defined algebraically for real weights.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent random
choices. The censored pair register is local. Defined here. -/
noncomputable def edge {I J : Type*} (E : I → J → Bool) (p : I → ℝ) (q : J → ℝ) (Z : ℝ) i j :=
  if E i j then p i*q j/Z else 0

private theorem sumSplit {I J : Type*} [Fintype I] [Fintype J] (f : I → J → ℝ)
    (r : I → ℝ) (c : J → ℝ) (rows : ∀ i, ∑ j, f i j = 0) (cols : ∀ j, ∑ i, f i j = 0) :
    ∑ i,∑ j,f i j*(r i+c j)=0 := by
  calc ∑ i,∑ j,f i j*(r i+c j) = (∑ i,(∑ j,f i j)*r i)+∑ j,(∑ i,f i j)*c j := by
         simp_rw [mul_add,sum_add_distrib,sum_mul]; congr 1; exact sum_comm
       _ = 0 := by simp [rows,cols]

/-- **The two retained marginals fix the entire accepted edge law.**
Use finite left and right label sets, one fixed mask, two pairs of strictly
positive real proposals and positive denominators. The denominators may
be their unobserved acceptance masses. Equality of all left marginals and
all right marginals is equivalent to equality on every allowed edge. No
joint frequencies, rejected-pair counts or connectivity assumption are
required. The statement also applies to unnormalized positive proposals.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent
proposals. The two-marginal observation is local. Proved here. -/
theorem joint {I J : Type*} [Fintype I] [Fintype J] (E : I → J → Bool) (p u : I → ℝ)
    (q v : J → ℝ) (Z W : ℝ) (hp : ∀ i, 0 < p i) (hu : ∀ i, 0 < u i)
    (hq : ∀ j, 0 < q j) (hv : ∀ j, 0 < v j) (hz : 0 < Z) (hw : 0 < W) :
    let A:=edge E p q Z
    let B:=edge E u v W
    ((∀ i,(∑ j,A i j)=∑ j,B i j) ∧ (∀ j,(∑ i,A i j)=∑ i,B i j)) ↔
      ∀ i j,E i j=true → A i j=B i j := by
  classical
  intro A B; constructor
  · rintro ⟨rows,cols⟩; let f:=fun i j => A i j-B i j
    let l:=fun i => Real.log (p i)-Real.log (u i)
    let r:=fun j => Real.log (q j)-Real.log (v j)-Real.log Z+Real.log W
    have ident i j (e : E i j = true) : l i+r j=Real.log (A i j)-Real.log (B i j) := by
      simp only [A,B,edge,e,ite_true,l,r,Real.log_div (mul_pos (hp i) (hq j)).ne' hz.ne',
        Real.log_div (mul_pos (hu i) (hv j)).ne' hw.ne',Real.log_mul (hp i).ne' (hq j).ne',
        Real.log_mul (hu i).ne' (hv j).ne']; ring
    have posA i j (e : E i j = true) : 0<A i j := by
      simpa [A,edge,e] using div_pos (mul_pos (hp i) (hq j)) hz
    have posB i j (e : E i j = true) : 0<B i j := by
      simpa [B,edge,e] using div_pos (mul_pos (hu i) (hv j)) hw
    have strict i j (e : E i j = true) (ne : A i j≠B i j) : 0<f i j*(l i+r j) := by
      rw [ident i j e]; dsimp only [f]; rcases lt_or_gt_of_ne ne with h|h
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr (Real.log_lt_log (posA i j e) h))
      · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (Real.log_lt_log (posB i j e) h))
    have nonneg i j : 0≤f i j*(l i+r j) := by
      by_cases ne : A i j=B i j; · simp [f,ne]
      cases e : E i j
      · simp [f,A,B,edge,e]
      · exact (strict i j e ne).le
    have zero:=sumSplit f l r (fun i => by simp [f,sum_sub_distrib,rows i])
      (fun j => by simp [f,sum_sub_distrib,cols j])
    have each i := (sum_eq_zero_iff_of_nonneg
      (fun i _ => sum_nonneg (fun j _ => nonneg i j))).mp zero i (mem_univ i)
    intro i j e; by_contra ne; exact (strict i j e ne).ne' ((sum_eq_zero_iff_of_nonneg
      (fun j _ => nonneg i j)).mp (each i) j (mem_univ j))
  · intro h; have eq i j : A i j=B i j := by
      cases e : E i j
      · simp [A,B,edge,e]
      · exact h i j e
    exact ⟨fun i => sum_congr rfl (fun j _ => eq i j),fun j => sum_congr rfl (fun i _ => eq i j)⟩

/-- **All compatible changes rescale left and right labels reciprocally on each component.**
Both source pairs are strictly positive and both denominators are positive.
Name the components of the finite permitted-pair graph on each side. Every
name occurs on the left, every right label has an allowed partner and the
two names agree on every allowed edge. Left labels have the same component
precisely when they are connected through shared right partners. The two
separate retained marginals coincide exactly when the new left weight is
the old weight times a positive component scale, and the new right weight
is the old weight times the denominator ratio divided by that scale. The
component scales for such a change are unique.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent choices.
The componentwise ambiguity is local. Proved here. -/
theorem components {I J C : Type*} [Fintype I] [Fintype J] (E : I → J → Bool)
    (a : I → C) (b : J → C) (onto : Function.Surjective a) (live : ∀ j, ∃ i, E i j = true)
    (agree : ∀ i j, E i j = true → a i = b j)
    (classes : ∀ i k, a i = a k ↔ Relation.EqvGen (fun x y => ∃ j, E x j = true ∧ E y j = true) i k)
    (p u : I → ℝ) (q v : J → ℝ) (Z W : ℝ) (hp : ∀ i, 0 < p i) (hu : ∀ i, 0 < u i)
    (hq : ∀ j, 0 < q j) (hv : ∀ j, 0 < v j) (hz : 0 < Z) (hw : 0 < W) :
    let A:=edge E p q Z
    let B:=edge E u v W
    ((∀ i,(∑ j,A i j)=∑ j,B i j) ∧ (∀ j,(∑ i,A i j)=∑ i,B i j)) ↔
      ∃! t : C → ℝ,(∀ k,0<t k) ∧ (∀ i,u i=t (a i)*p i) ∧ ∀ j,v j=(W/Z)/t (b j)*q j := by
  classical
  intro A B
  have jointEq : ((∀ i,(∑ j,A i j)=∑ j,B i j) ∧ (∀ j,(∑ i,A i j)=∑ i,B i j)) ↔
      ∀ i j,E i j=true → A i j=B i j := joint E p u q v Z W hp hu hq hv hz hw
  rw [jointEq]; constructor
  · intro eq; let scale:=fun i => u i/p i
    have edgeEq i j (e : E i j = true) : scale i=(W/Z)*(q j/v j) := by
      have k:=eq i j e; change edge E p q Z i j=edge E u v W i j at k
      simp only [edge,e,ite_true] at k; dsimp only [scale]
      field_simp [hz.ne',hw.ne',(hp i).ne',(hv j).ne'] at k ⊢; linarith only [k]
    have walk i k (path : Relation.EqvGen (fun x y => ∃ j,E x j=true ∧ E y j=true) i k) :
        scale i=scale k := by
      induction path with
      | rel x y hk => obtain ⟨j,xj,yj⟩:=hk; rw [edgeEq x j xj,edgeEq y j yj]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jk => exact ih.trans jk
    let t:=fun k => scale (Function.surjInv onto k)
    have key i : t (a i)=scale i :=
      walk _ i ((classes ..).mp (Function.rightInverse_surjInv onto _))
    have left i : u i=t (a i)*p i := by rw [key]; exact (div_mul_cancel₀ _ (hp i).ne').symm
    have pos k : 0<t k := div_pos (hu _) (hp _)
    refine ⟨t,⟨pos,left,?_⟩,?_⟩
    · intro j; obtain ⟨i,e⟩:=live j; rw [←agree i j e,key,edgeEq i j e]
      field_simp [hz.ne',hw.ne',(hq j).ne',(hv j).ne']
    · intro t' h; funext k; obtain ⟨i,rfl⟩:=onto k
      exact mul_right_cancel₀ (hp i).ne' ((h.2.1 i).symm.trans (left i))
  · rintro ⟨t,⟨pos,left,right⟩,_⟩ i j e
    change edge E p q Z i j=edge E u v W i j
    simp only [edge,e,ite_true,left,right,agree i j e]; field_simp [hz.ne',hw.ne',(pos _).ne']

/-- **Every positive component rescaling gives normalized proposals with the same retained pairs.**
Both original weight tables are strictly positive on finite nonempty rosters.
Their common reference denominator is positive.
An allowed edge has the same component name at both ends. Multiply each left
weight by a positive scale for its component and divide each right weight
by that scale, then normalize each side separately. The resulting proposals
are positive and normalized, and give exactly the old retained pair table
when the denominator is divided by the product of the two normalizers. If
the original denominator was the acceptance probability, the new one is too.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent
proposals. The acceptance normalization is local. Proved here. -/
theorem rescale {I J C : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (E : I → J → Bool) (a : I → C) (b : J → C) (same : ∀ i j, E i j = true → a i = b j)
    (p : I → ℝ) (q : J → ℝ) (t : C → ℝ) (pp : ∀ i, 0 < p i) (qp : ∀ j, 0 < q j)
    (tp : ∀ c, 0 < t c) (Z : ℝ) (zp : 0 < Z) :
    let X:=∑ i,p i*t (a i)
    let Y:=∑ j,q j/t (b j)
    let u:=fun i => p i*t (a i)/X
    let v:=fun j => q j/t (b j)/Y
    (∑ i,u i)=1 ∧ (∑ j,v j)=1 ∧ (∀ i,0<u i) ∧ (∀ j,0<v j) ∧
      edge E u v (Z/(X*Y))=edge E p q Z := by
  classical
  intro X Y u v
  have xp : 0<X := sum_pos (fun i _ => mul_pos (pp i) (tp _)) univ_nonempty
  have yp : 0<Y := sum_pos (fun j _ => div_pos (qp j) (tp _)) univ_nonempty
  refine ⟨?_,?_,fun i => div_pos (mul_pos (pp i) (tp _)) xp,
    fun j => div_pos (div_pos (qp j) (tp _)) yp,?_⟩
  · dsimp only [u]; rw [←sum_div]; exact div_self xp.ne'
  · dsimp only [v]; rw [←sum_div]; exact div_self yp.ne'
  · funext i j; cases e : E i j
    · simp [edge,e]
    · simp only [edge,e,ite_true,u,v,same i j e]; field_simp [zp.ne',xp.ne',yp.ne',(tp _).ne']

/-- **With two or more components the compatible acceptance masses fill a half-open interval.**
Give the strictly positive total proposal masses on each side of every
component of a finite permitted-pair graph and a positive reference
acceptance mass Z. There are at least two different component names. Under
all positive reciprocal component rescalings with both sides separately
renormalized, a rate R is attained exactly when it is positive and at most
Z divided by the square of the sum of the geometric means of corresponding
left and right masses. At the upper endpoint the rescaled left and right
component distributions can be identical. The algebraic range statement
also permits unnormalized component totals and arbitrary positive Z.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies finite
randomization. The acceptance range is local. Proved here. -/
theorem envelope {C : Type*} [Fintype C] (a b : C) (ne : a ≠ b)
    (P Q : C → ℝ) (pp : ∀ i, 0 < P i) (qp : ∀ i, 0 < Q i) (Z R : ℝ) (zp : 0 < Z) :
    let m:=fun i => Real.sqrt (P i*Q i)
    let S:=∑ i,m i
    (∃ t : C → ℝ,(∀ i,0<t i) ∧ Z=R*((∑ i,P i*t i)*(∑ i,Q i/t i))) ↔
      0<R ∧ R*S^2≤Z := by
  classical
  intro m S; let _ : Nonempty C:=⟨a⟩
  have mp i : 0<m i := Real.sqrt_pos_of_pos (mul_pos (pp i) (qp i))
  have ms i : m i^2=P i*Q i := Real.sq_sqrt (mul_pos (pp i) (qp i)).le
  constructor
  · rintro ⟨t,tp,eq⟩; let l:=fun i => Real.sqrt (P i*t i); let r:=fun i => Real.sqrt (Q i/t i)
    have ll i : l i^2=P i*t i := Real.sq_sqrt (mul_pos (pp i) (tp i)).le
    have rr i : r i^2=Q i/t i := Real.sq_sqrt (div_pos (qp i) (tp i)).le
    have prod i : l i*r i=m i := by
      dsimp [l,r,m]; rw [←Real.sqrt_mul (mul_pos (pp i) (tp i)).le]
      congr 1; field_simp [(tp i).ne']
    have cs:=sum_mul_sq_le_sq_mul_sq univ l r; simp_rw [prod,ll,rr] at cs
    have lp : 0<∑ i,P i*t i := sum_pos (fun i _ => mul_pos (pp i) (tp i)) univ_nonempty
    have rp : 0<∑ i,Q i/t i := sum_pos (fun i _ => div_pos (qp i) (tp i)) univ_nonempty
    have pr : 0<R := pos_of_mul_pos_left (eq ▸ zp) (mul_pos lp rp).le
    exact ⟨pr,eq ▸ mul_le_mul_of_nonneg_left cs pr.le⟩
  · rintro ⟨rp,bound⟩; let A:=m a; let B:=∑ i ∈ univ.erase a,m i
    have ap : 0<A := mp a
    have bp : 0<B := sum_pos (fun i _ => mp i) ⟨b,mem_erase.mpr ⟨ne.symm,mem_univ _⟩⟩
    have add : B+A=S := sum_erase_add univ m (mem_univ a)
    let d:=(Z/R-S^2)/(A*B); have dp : 0≤d := div_nonneg
      (sub_nonneg.mpr ((le_div_iff₀ rp).mpr (by linarith))) (mul_pos ap bp).le
    let u:=(d+2+Real.sqrt (d^2+4*d))/2
    have up : 0<u := by dsimp [u]; positivity
    have root : u^2+1=(d+2)*u := by
      have h:=Real.sq_sqrt (show 0≤d^2+4*d by positivity); dsimp [u]; nlinarith
    let t:=fun i => (m i/P i)*(if i=a then u else 1)
    have tp i : 0<t i := mul_pos (div_pos (mp i) (pp i)) (by split_ifs <;> positivity)
    have pval i : P i*t i=m i*(if i=a then u else 1) := by dsimp [t]; field_simp [(pp i).ne']
    have qval i : Q i/t i=m i/(if i=a then u else 1) := by
      have e:=ms i; dsimp [t]; split_ifs <;> field_simp [(pp i).ne',(mp i).ne',up.ne'] <;> nlinarith
    have x : (∑ i,P i*t i)=B+A*u := by
      simp_rw [pval]; rw [←sum_erase_add _ _ (mem_univ a)]; simp only [ite_true]
      congr 1; apply sum_congr rfl; intro i im; simp [(mem_erase.mp im).1]
    have y : (∑ i,Q i/t i)=B+A/u := by
      simp_rw [qval]; rw [←sum_erase_add _ _ (mem_univ a)]; simp only [ite_true]
      congr 1; apply sum_congr rfl; intro i im; simp [(mem_erase.mp im).1]
    refine ⟨t,tp,?_⟩; rw [x,y]; have val : d*(A*B)=Z/R-S^2 := div_mul_cancel₀ _ (mul_pos ap bp).ne'
    have z : Z=R*(S^2+A*B*d) := by field_simp [rp.ne'] at val; linarith
    rw [z,←add]; congr 1; field_simp [up.ne']; linear_combination -A*B*root

private theorem group {L C : Type*} [Fintype L] [Fintype C] [DecidableEq C]
    (f : L → C) (w : L → ℝ) (t : C → ℝ) :
      (∑ k,(∑ i ∈ univ.filter (fun i => f i=k),w i)*t k)=∑ i,w i*t (f i) := by
  simp_rw [sum_mul,sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro i _; simp

/-- **The sharp rate interval is attained by actual normalized proposal laws on the named labels.**
Give strictly positive proposal weights on finite nonempty left and right
rosters and a Boolean pair mask. Both sides meet every component, every right
label has an allowed partner, edge endpoints have the same component name,
and two left labels belong to one component exactly when linked through
shared right partners. There are at least two components. Let Z be the
positive sum of allowed products, the acceptance mass for normalized
weights. A positive rival has exactly the same
retained left and right marginals and acceptance R if and only if R lies
in the half-open interval from zero to Z divided by the squared sum of the
geometric means of corresponding unconditional component masses. The top
rate is included, and its defining masses can include repeated values.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent label
draws. The attainable source-law interval is local. Proved here. -/
theorem rates {I J C : Type*} [Fintype I] [Fintype J] [Fintype C] [DecidableEq C]
    (E : I → J → Bool) (a : I → C) (b : J → C) (c d : C) (ne : c ≠ d)
    (al : Function.Surjective a) (br : Function.Surjective b) (live : ∀ j, ∃ i, E i j = true)
    (agree : ∀ i j, E i j = true → a i = b j)
    (cls : ∀ i k, a i = a k ↔ Relation.EqvGen (fun x y => ∃ j, E x j = true ∧ E y j = true) i k)
    (p : I → ℝ) (q : J → ℝ) (pp : ∀ i, 0 < p i) (qp : ∀ j, 0 < q j)
    (Z R : ℝ) (zp : 0 < Z)
    (zval : Z = ∑ i, ∑ j, if E i j then p i * q j else 0) :
    let P:=fun k => ∑ i ∈ univ.filter (fun i => a i=k),p i
    let Q:=fun k => ∑ j ∈ univ.filter (fun j => b j=k),q j
    let A:=edge E p q Z
    (∃ u : I → ℝ, ∃ v : J → ℝ, (∀ i,0<u i) ∧ (∀ j,0<v j) ∧ (∑ i,u i)=1 ∧ (∑ j,v j)=1 ∧
      0<R ∧ R=(∑ i,∑ j,if E i j then u i*v j else 0) ∧
      (∀ i,(∑ j,A i j)=∑ j,edge E u v R i j) ∧ (∀ j,(∑ i,A i j)=∑ i,edge E u v R i j)) ↔
      0<R ∧ R*(∑ k,Real.sqrt (P k*Q k))^2≤Z := by
  classical
  intro P Q A; obtain ⟨i0,_⟩:=al c; obtain ⟨j0,_⟩:=br c
  let _ : Nonempty I:=⟨i0⟩; let _ : Nonempty J:=⟨j0⟩
  have ps k : 0<P k := by
    obtain ⟨i,e⟩:=al k; exact sum_pos (fun x _ => pp x) ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have qs k : 0<Q k := by
    obtain ⟨i,e⟩:=br k; exact sum_pos (fun x _ => qp x) ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have totals (t : C → ℝ) : (∑ k,P k*t k)=∑ i,p i*t (a i) := by
    simpa only [P] using group a p t
  have rights (t : C → ℝ) : (∑ k,Q k/t k)=∑ j,q j/t (b j) := by
    simpa only [Q,div_eq_mul_inv] using group b q (fun k => (t k)⁻¹)
  have env:=envelope c d ne P Q ps qs Z R zp
  change (∃ t : C → ℝ,(∀ i,0<t i) ∧ Z=R*((∑ k,P k*t k)*(∑ k,Q k/t k))) ↔ _ at env
  rw [←env]; constructor
  · rintro ⟨u,v,up,vp,un,vn,rp,_,obs⟩
    have found:=components E a b al live agree cls p u q v Z R pp up qp vp zp rp
    obtain ⟨t,⟨pos,left,right⟩,_⟩:=found.mp obs
    have X : (∑ k,P k*t k)=1 := by
      rw [totals,←un]; apply sum_congr rfl; intro i _; rw [left,mul_comm]
    have Y : (R/Z)*(∑ k,Q k/t k)=1 := by
      rw [rights,mul_sum,←vn]; apply sum_congr rfl; intro i _; rw [right]; ring
    refine ⟨t,pos,?_⟩; rw [X,one_mul]; field_simp [zp.ne'] at Y; linarith
  · rintro ⟨t,pos,rate⟩; let X:=∑ i,p i*t (a i); let Y:=∑ j,q j/t (b j)
    have xx : 0<X := sum_pos (fun i _ => mul_pos (pp i) (pos _)) univ_nonempty
    have yy : 0<Y := sum_pos (fun j _ => div_pos (qp j) (pos _)) univ_nonempty
    rw [totals,rights] at rate; have eq : Z/(X*Y)=R := (div_eq_iff (mul_pos xx yy).ne').mpr rate
    let u:=fun i => p i*t (a i)/X; let v:=fun j => q j/t (b j)/Y
    obtain ⟨un,vn,up,vp,match'⟩:=rescale E a b agree p q t pp qp pos Z zp
    change edge E u v (Z/(X*Y))=A at match'; rw [eq] at match'
    have rp : 0<R := eq ▸ div_pos zp (mul_pos xx yy)
    have prob i j : (if E i j then u i*v j else 0)=(R/Z)*(if E i j then p i*q j else 0) := by
      have e:=congrFun (congrFun match' i) j; change edge E u v R i j=edge E p q Z i j at e
      cases h : E i j <;> simp [edge,h] at e ⊢; field_simp [rp.ne',zp.ne'] at e ⊢; linarith
    refine ⟨u,v,up,vp,un,vn,rp,?_,?_,?_⟩
    · simp_rw [prob,←mul_sum]; rw [←zval,div_mul_cancel₀ _ zp.ne']
    · rw [match']; exact fun _ => rfl
    · rw [match']; exact fun _ => rfl

/-- **A normalized component allocation is already at its acceptance ceiling exactly at balance.**
On a finite nonempty roster of components, let P and Q be their positive
left and right masses, each with total one. For a positive acceptance mass
Z, its component-rescaling ceiling equals Z exactly when every component
has equal left and right mass. Thus no positive rescaling can improve an
already balanced allocation. This includes the single-component case.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The draft supplies independent
proposals. The maximum-rate equality condition is local. Proved here. -/
theorem balance {C : Type*} [Fintype C] [Nonempty C] (P Q : C → ℝ) (Z : ℝ) (zp : 0 < Z)
    (pp : ∀ i, 0 < P i) (qp : ∀ i, 0 < Q i) (pn : ∑ i, P i = 1) (qn : ∑ i, Q i = 1) :
    Z/(∑ i,Real.sqrt (P i*Q i))^2=Z ↔ P=Q := by
  classical
  let T:=∑ i,Real.sqrt (P i*Q i)
  have pos : 0<T := sum_pos (fun i _ => Real.sqrt_pos_of_pos (mul_pos (pp i) (qp i))) univ_nonempty
  change Z/T^2=Z ↔ _
  constructor
  · intro eq; rw [div_eq_iff (pow_pos pos 2).ne'] at eq
    have norm : T=1 := by
      have h : Z*(T^2-1)=0 := by linarith
      have e:=sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left zp.ne'); nlinarith
    let A:=fun i => Real.sqrt (P i); let B:=fun i => Real.sqrt (Q i)
    have val i : (A i-B i)^2=P i+Q i-2*Real.sqrt (P i*Q i) := by
      dsimp [A,B]; rw [Real.sqrt_mul (pp i).le]
      nlinarith [Real.sq_sqrt (pp i).le,Real.sq_sqrt (qp i).le]
    have tot : (∑ i,(A i-B i)^2)=0 := by
      simp_rw [val]; rw [sum_sub_distrib,sum_add_distrib,←mul_sum,pn,qn]
      change 1+1-2*T=0; rw [norm]; norm_num
    funext i
    have e:=(sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (A i-B i))).mp tot i (mem_univ i)
    have same : A i=B i := sub_eq_zero.mp (by by_contra ne; exact (pow_ne_zero 2 ne) e)
    rw [←Real.sq_sqrt (pp i).le,←Real.sq_sqrt (qp i).le]; exact congrArg (·^2) same
  · rintro rfl; have e : T=1 := by simpa [T,←pow_two,Real.sqrt_sq (pp _).le] using pn
    rw [e]; simp

end AcceptedProduct
