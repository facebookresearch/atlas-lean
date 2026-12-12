/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-! # Minimum-norm representatives of Gaussian residue classes -/

namespace MetaMathlibExt
open Ideal
private abbrev G := GaussianInt
private abbrev Q (β : G) := G ⧸ span {β}
private abbrev f (β : G) := Ideal.Quotient.mk (span {β})
private def mins (β : G) (c : Q β) : Set G := {z | f β z=c ∧ ∀ t, f β t=c → z.norm≤t.norm}
private def U (a b : ℤ) (z : G) := a*z.re+b*z.im
private def V (a b : ℤ) (z : G) := a*z.im-b*z.re
private def mk (u v : ℤ) : G := ⟨u,v⟩
private lemma eqf {β x y : G} : f β x=f β y ↔ β∣x-y := Ideal.Quotient.eq.trans mem_span_singleton
private lemma line {L s : ℤ} (pos : 0 < L) (lo : 0 ≤ s) (hi : s < L) (j : ℤ) :
    (∀ k : ℤ, (s-L*j)^2≤(s-L*k)^2) ↔ (j=0 ∧ 2*s≤L ∨ j=1 ∧ L≤2*s) := by
  have bounds (k : ℤ) : (k≤0 → L*k≤0) ∧ (1≤k → L≤L*k) :=
    ⟨mul_nonpos_of_nonneg_of_nonpos pos.le,fun h ↦ by
      simpa using mul_le_mul_of_nonneg_left h pos.le⟩
  have left (k : ℤ) (H : k≤0) : s≤|s-L*k| :=
    le_trans (by have := (bounds k).1 H; omega) (le_abs_self _)
  have right (k : ℤ) (H : 1≤k) : L-s≤|s-L*k| :=
    le_trans (by have := (bounds k).2 H; omega) (neg_le_abs _)
  have one : |s-L*1|=L-s := by rw [mul_one,abs_of_neg (by omega)]; ring
  have zero : |s-L*0|=s := by simp [lo]
  simp only [sq_le_sq] at *
  constructor
  · intro H; have h0 := H 0; have h1 := H 1; rw [zero] at h0; rw [one] at h1
    by_cases a : j<0
    · have neg := mul_neg_of_pos_of_neg pos a; have K := le_abs_self (s-L*j); omega
    by_cases b : 1<j
    · have gt := mul_lt_mul_of_pos_left b pos; rw [mul_one] at gt
      have K := neg_le_abs (s-L*j); omega
    have cases : j=0 ∨ j=1 := by omega
    rcases cases with rfl|rfl
    · rw [zero] at h1; exact Or.inl ⟨rfl,by omega⟩
    · rw [one] at h0; exact Or.inr ⟨rfl,by omega⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩) k
    · rw [zero]; by_cases a : k≤0
      · exact left k a
      · exact le_trans (by omega) (right k (by omega))
    · rw [one]; by_cases a : k≤0
      · exact le_trans (by omega) (left k a)
      · exact right k (by omega)
private def choices (L s : ℤ) : Set ℤ := {j | j=0 ∧ 2*(s%L)≤L ∨ j=1 ∧ L≤2*(s%L)}
private lemma choicesCard (L s : ℤ) : (choices L s).ncard=if 2*(s%L)=L then 2 else 1 := by
  classical
  rcases lt_trichotomy (2*(s%L)) L with h|h|h
  · have eq : choices L s={0} := by ext; simp [choices,h.le,not_le.mpr h]
    simp [eq,h.ne]
  · have eq : choices L s={0,1} := by ext; simp [choices,h]
    simp [eq,h]
  · have eq : choices L s={1} := by ext; simp [choices,h.le,not_le.mpr h]
    simp [eq,h.ne']
private lemma geometry (a b g L : ℤ) (G0 : 0 < g) (L0 : 0 < L) (size : L = g * (a ^ 2 + b ^ 2))
    (β : G) (βr : β.re = g * a) (βi : β.im = g * b) (z : G) :
    (mins β (f β z)).ncard=(if 2*((U a b z)%L)=L then 2 else 1)*
      (if 2*((V a b z)%L)=L then 2 else 1) := by
  classical
  have nz : β≠0 := by
    intro H; rw [H] at βr βi; change 0=g*a at βr; change 0=g*b at βi
    obtain rfl := (mul_eq_zero.mp βr.symm).resolve_left G0.ne'
    obtain rfl := (mul_eq_zero.mp βi.symm).resolve_left G0.ne'
    norm_num at size; omega
  have norm (r : G) : (a^2+b^2)*r.norm=(U a b r)^2+(V a b r)^2 := by
    dsimp [U,V,Zsqrtd.norm_def]; ring
  let val (i j : ℤ) := z-β*mk (U a b z/L+i) (V a b z/L+j)
  have uv (i j : ℤ) : U a b (val i j)=U a b z%L-L*i ∧ V a b (val i j)=V a b z%L-L*j := by
    have E := Int.emod_add_mul_ediv (U a b z) L; have F := Int.emod_add_mul_ediv (V a b z) L
    dsimp only [val,U,V,mk] at E F ⊢
    simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul,βr,βi] at *
    constructor <;> rw [size] at E F ⊢ <;> first | linear_combination -E | linear_combination -F
  have cls (i j : ℤ) : f β (val i j)=f β z := eqf.mpr ⟨-(mk _ _),by dsimp [val]; ring⟩
  have all (w : G) (H : f β w=f β z) : ∃ i j, val i j=w := by
    obtain ⟨t,T⟩ := eqf.mp H; refine ⟨-t.re-U a b z/L,-t.im-V a b z/L,?_⟩
    have C : mk (U a b z/L+(-t.re-U a b z/L)) (V a b z/L+(-t.im-V a b z/L))= -t := by
      apply Zsqrtd.ext <;> change _=-_ <;> dsimp [mk] <;> ring
    dsimp only [val]; rw [C]; linear_combination -T
  have inject (i j k l : ℤ) (H : val i j=val k l) : i=k ∧ j=l := by
    have d := mul_left_cancel₀ nz (sub_right_injective (b:=z) H)
    have r := congrArg Zsqrtd.re d; have s := congrArg Zsqrtd.im d; dsimp only [mk] at r s; omega
  have den : 0<a^2+b^2 := pos_of_mul_pos_right (size ▸ L0) G0.le
  have compare (i j k l : ℤ) : (val i j).norm≤(val k l).norm ↔
      ((U a b z)%L-L*i)^2+((V a b z)%L-L*j)^2≤((U a b z)%L-L*k)^2+((V a b z)%L-L*l)^2 := by
    rw [← mul_le_mul_iff_right₀ den,norm,norm,(uv i j).1,(uv i j).2,(uv k l).1,(uv k l).2]
  have rule (i j : ℤ) : val i j∈mins β (f β z) ↔ i∈choices L (U a b z) ∧ j∈choices L (V a b z) := by
    let s := U a b z % L; let t := V a b z % L
    have ls := line (s:=s) L0 (Int.emod_nonneg _ L0.ne') (Int.emod_lt_of_pos _ L0)
    have lt := line (s:=t) L0 (Int.emod_nonneg _ L0.ne') (Int.emod_lt_of_pos _ L0)
    constructor
    · rintro ⟨_,H⟩; constructor
      · apply (ls i).mp; intro k
        exact (add_le_add_iff_right _).mp ((compare i j k j).mp (H _ (cls k j)))
      · apply (lt j).mp; intro l
        exact (add_le_add_iff_left _).mp ((compare i j i l).mp (H _ (cls i l)))
    · rintro ⟨I,J⟩; refine ⟨cls ..,?_⟩; intro w W; obtain ⟨k,l,rfl⟩ := all w W
      exact (compare ..).mpr (add_le_add ((ls i).mpr I k) ((lt j).mpr J l))
  let s := choices L (U a b z); let t := choices L (V a b z)
  have C := Set.ncard_congr (s:=s ×ˢ t) (t:=mins β (f β z)) (fun p _ ↦ val p.1 p.2)
    (fun _ H ↦ (rule ..).mpr H) (fun _ _ _ _ H ↦ Prod.ext (inject _ _ _ _ H).1 (inject _ _ _ _ H).2)
    (fun w H ↦ by obtain ⟨i,j,E⟩ := all w H.1; exact ⟨(i,j),(rule i j).mp (E ▸ H),E⟩)
  rw [← C,Set.ncard_prod]; simp only [s,t,choicesCard]

private lemma grid (a b c d : ℤ) (G L : ℕ) [NeZero G] [NeZero L]
    (bez : a * c + b * d = 1) (size : (L : ℤ) = G * (a ^ 2 + b ^ 2)) (β : GaussianInt)
    (βr : β.re = G * a) (βi : β.im = G * b) : ∃ e : Q β ≃ (ZMod L × ZMod G),
    ∀ z, e (f β z)=((U a b z:ZMod L),(V c d z:ZMod G)) := by
  classical
  let g (z : GaussianInt) := ((U a b z:ZMod L),(V c d z:ZMod G))
  have u (z : GaussianInt) : U a b (β*z)=L*z.re := by
    dsimp [U]; rw [βr,βi,size]; ring
  have v (z : GaussianInt) : V c d (β*z)=G*(z.im+(c*b-d*a)*z.re) := by
    dsimp [V]; rw [βr,βi]; linear_combination G*z.im*bez
  have coords (x y : GaussianInt) (H : U a b x=U a b y) (J : V c d x=V c d y) : x=y := by
    dsimp [U,V] at H J; apply Zsqrtd.ext
    · linear_combination c*H-b*J-(x.re-y.re)*bez
    · linear_combination d*H+a*J-(x.im-y.im)*bez
  have div (z : GaussianInt) : β∣z ↔ (L:ℤ)∣U a b z ∧ (G:ℤ)∣V c d z := by
    constructor
    · rintro ⟨q,rfl⟩; rw [u,v]; exact ⟨dvd_mul_right ..,dvd_mul_right ..⟩
    · rintro ⟨⟨s,S⟩,⟨t,T⟩⟩; refine ⟨mk s (t-(c*b-d*a)*s),coords _ _ ?_ ?_⟩
      · rw [u]; exact S
      · rw [v,T]; dsimp only [mk]; ring
  have ker (x y : GaussianInt) : f β x=f β y ↔ g x=g y := by
    rw [eqf,div]; dsimp only [g]; rw [Prod.ext_iff]
    simp only [ZMod.intCast_eq_intCast_iff_dvd_sub]; dsimp only [U,V]
    simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,mul_sub]
    constructor <;> rintro ⟨⟨i,I⟩,⟨j,J⟩⟩ <;>
      exact ⟨⟨-i,by linear_combination -I⟩,⟨-j,by linear_combination -J⟩⟩
  have onto : Function.Surjective g := by
    rintro ⟨x,y⟩; obtain ⟨s,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective y
    refine ⟨mk (c*s-b*t) (d*s+a*t),Prod.ext (congrArg (Int.cast : ℤ → ZMod L) ?_)
      (congrArg (Int.cast : ℤ → ZMod G) ?_)⟩ <;> dsimp [mk,U,V] <;>
      first | linear_combination s*bez | linear_combination t*bez
  choose rep repF using (Ideal.Quotient.mk_surjective (I:=span {β})); let H (q : Q β) := g (rep q)
  have val (z : GaussianInt) : H (f β z)=g z := (ker ..).mp (repF _)
  have bi : Function.Bijective H := by
    constructor
    · intro x y X; exact (repF x).symm.trans (((ker ..).mpr X).trans (repF y))
    · intro p; obtain ⟨z,rfl⟩ := onto p; exact ⟨_,val z⟩
  exact ⟨Equiv.ofBijective H bi,val⟩
private lemma freq {S : Type*} {G L : ℕ} (e : S ≃ (ZMod L × ZMod G)) [NeZero L] [NeZero G] :
    {x : S | 2*(e x).1.val=L}.ncard=(if Even L then G else 0) := by
  classical
  have pos := Nat.pos_of_ne_zero (NeZero.ne L)
  by_cases ev : Even L
  · obtain ⟨k,K⟩ := ev; have H : k<L := by omega
    have Z : ∀ x : ZMod L, 2*x.val=L ↔ x=(k:ZMod L) := by
      intro x; rw [← (ZMod.val_injective L).eq_iff,ZMod.val_natCast,Nat.mod_eq_of_lt H]; omega
    have seteq : {x : S | 2*(e x).1.val=L}=e ⁻¹' ({(k:ZMod L)} ×ˢ (Set.univ:Set (ZMod G))) := by
      ext; exact (Z _).trans (by simp)
    rw [seteq,Set.ncard_preimage_of_injective_subset_range e.injective (by simp),Set.ncard_prod,
      Set.ncard_singleton,Set.ncard_univ,Nat.card_zmod,one_mul,ite_eq_left ⟨k,K⟩]
  · have eq : {x : S | 2*(e x).1.val=L}=∅ := by
      ext x; simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
      intro t; exact ev ⟨(e x).1.val,by omega⟩
    simp [ev,eq]
private lemma uniform (β : G) (g L : ℕ) [NeZero g] [NeZero L] (a b c d : ℤ)
    (bez : a * c + b * d = 1) (size : (L : ℤ) = g * (a ^ 2 + b ^ 2))
    (βr : β.re = g * a) (βi : β.im = g * b) :
    let N := L*g; let count (k : ℕ) := {q : Q β | (mins β q).ncard=k}.ncard
    count 1=(if Even N then N-2*g+1 else N) ∧ count 2=(if Even N then 2*g-2 else 0) ∧
      count 4=(if Even N then 1 else 0) ∧ (∀ q : Q β, (mins β q).ncard∈({1,2,4}:Set ℕ)) := by
  classical
  obtain ⟨e,E⟩ := grid a b c d g L bez size β βr βi
  have pos : (0:ℤ)<L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have gp : (0:ℤ)<g := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne g)
  let ii : G := ⟨0,1⟩
  have rot : (f β ii)^2= -1 := by rw [← map_pow,show ii^2= -1 by decide,map_neg,map_one]
  let turn : Q β ≃ Q β := {
    toFun := fun x ↦ -(f β ii)*x
    invFun := fun x ↦ f β ii*x
    left_inv := fun x ↦ by dsimp only; rw [← mul_assoc,mul_neg,← sq,rot]; simp
    right_inv := fun x ↦ by dsimp only; rw [← mul_assoc,neg_mul,← sq,rot]; simp }
  let A : Set (Q β) := {x | 2*(e x).1.val=L}; let B : Set (Q β) := turn ⁻¹' A
  have fa := freq e; change A.ncard=_ at fa
  have fb : B.ncard=A.ncard := Set.ncard_preimage_of_injective_subset_range turn.injective (by simp)
  have ties (z : G) : (f β z∈A ↔ 2*(U a b z%L)=L) ∧ (f β z∈B ↔ 2*(V a b z%L)=L) := by
    have H (z : G) : f β z∈A ↔ 2*(U a b z%L)=L := by
      change 2*(e (f β z)).1.val=L ↔ _; rw [E]
      exact_mod_cast (by rw [← ZMod.val_intCast] :
         2*((((U a b z:ZMod L).val):ℤ))=L ↔ 2*(U a b z%L)=L)
    refine ⟨H z,?_⟩; change -(f β ii)*f β z∈A ↔ _; rw [← map_neg,← map_mul,H]
    have Z : U a b (-ii*z)=V a b z := by dsimp [ii,U,V]; simp; ring
    rw [Z]
  have val (q : Q β) : (mins β q).ncard=(if q∈A then 2 else 1)*(if q∈B then 2 else 1) := by
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [geometry a b g L gp pos size β βr βi z,(ties z).1,(ties z).2]
  have card : Nat.card (Q β)=L*g := by
    rw [Nat.card_congr e,Nat.card_prod,Nat.card_zmod,Nat.card_zmod]
  let _ := Finite.of_injective e e.injective
  have even : Even (L*g) ↔ Even L := by
    rw [Nat.even_mul]; refine or_iff_left_of_imp ?_; intro H
    obtain ⟨v,V⟩ := H; rw [V] at size; push_cast at size
    have h : Even (L:ℤ) := ⟨v*(a^2+b^2),by linear_combination size⟩; exact_mod_cast h
  have common (z t : G) (Z : f β z∈A∩B) (T : f β t∈A∩B) : f β z=f β t := by
    have H := (ties z).1.mp Z.1; have J := (ties z).2.mp Z.2
    have F := (ties t).1.mp T.1; have K := (ties t).2.mp T.2
    have D (u v : ℤ) (r : u%L=v%L) : (L:ℤ)∣u-v :=
      Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp r)
    obtain ⟨i,I⟩ := D _ _ (show U a b z%L=U a b t%L by omega)
    obtain ⟨j,J'⟩ := D _ _ (show V a b z%L=V a b t%L by omega)
    apply eqf.mpr; refine ⟨mk i j,?_⟩; apply Zsqrtd.ext
    all_goals simp only [Zsqrtd.re_sub,Zsqrtd.im_sub,Zsqrtd.re_mul,Zsqrtd.im_mul,βr,βi]
    all_goals dsimp only [mk,U,V] at *
    · apply mul_left_cancel₀ (show a^2+b^2≠0 by intro q; rw [q,mul_zero] at size; omega)
      rw [size] at I J'; linear_combination a*I-b*J'
    · apply mul_left_cancel₀ (show a^2+b^2≠0 by intro q; rw [q,mul_zero] at size; omega)
      rw [size] at I J'; linear_combination b*I+a*J'
  have intersect : (A∩B).ncard=if Even L then 1 else 0 := by
    by_cases h : Even L
    · have N : Even β.norm := by
        have e : β.norm=(L*g:ℕ) := by simp only [Zsqrtd.norm_def,βr,βi,Nat.cast_mul,size]; ring
        rw [e]; exact_mod_cast even.mpr h
      have parity : β.re%2=β.im%2 := by
        obtain ⟨t,T⟩ := N; have S := congrArg (Int.cast : ℤ → ZMod 2) T
        simp only [Zsqrtd.norm_def,Int.cast_add,Int.cast_mul,
          neg_mul,sub_neg_eq_add,one_mul] at S
        have M : (β.re:ZMod 2)=(β.im:ZMod 2) :=
          (show ∀ a b t : ZMod 2, a*a+b*b=t+t → a=b by decide) _ _ _ S
        have H := congrArg (fun z : ZMod 2 ↦ (z.val:ℤ)) M
        simpa only [ZMod.val_intCast,Nat.cast_ofNat] using H
      let z := mk ((β.re-β.im)/2) ((β.re+β.im)/2)
      have re : 2*z.re=β.re-β.im := by dsimp [z,mk]; omega
      have im : 2*z.im=β.re+β.im := by dsimp [z,mk]; omega
      have U0 : 2*U a b z=L  := by
        dsimp [U]; rw [size]; rw [βr,βi] at re im; linear_combination a*re+b*im
      have V0 : 2*V a b z=L  := by
        dsimp [V]; rw [size]; rw [βr,βi] at re im; linear_combination a*im-b*re
      have tie (a : ℤ) (h : 2*a=L) : 2*(a%L)=L := by rw [Int.emod_eq_of_lt (by omega) (by omega),h]
      have Z : f β z∈A∩B := ⟨(ties z).1.mpr (tie _ U0),(ties z).2.mpr (tie _ V0)⟩
      have only : A∩B={f β z} := by
        ext t; constructor
        · intro T; obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective t; exact common w z T Z
        · rintro rfl; exact Z
      simp [only,h]
    · have Z : A=∅ := (Set.ncard_eq_zero (s:=A)).mp (by simpa [h] using fa)
      simp [Z,h]
  have one : {q : Q β | (mins β q).ncard=1}=(A∪B)ᶜ := by
    ext q; by_cases h : q∈A <;> by_cases k : q∈B <;> simp [val,h,k]
  have two : {q : Q β | (mins β q).ncard=2}=(A∪B)\(A∩B) := by
    ext q; by_cases h : q∈A <;> by_cases k : q∈B <;> simp [val,h,k]
  have four : {q : Q β | (mins β q).ncard=4}=A∩B := by
    ext q; by_cases h : q∈A <;> by_cases k : q∈B <;> simp [val,h,k]
  have u := Set.ncard_union_add_ncard_inter A B
  have le := Set.ncard_le_ncard (Set.subset_univ (A∪B)); rw [Set.ncard_univ,card] at le
  dsimp only
  rw [one,two,four,Set.ncard_compl,card,Set.ncard_sdiff (by intro x h; exact Or.inl h.1)]
  simp only [even]
  rw [fb,fa,intersect] at u
  refine ⟨?_,?_,intersect,fun q ↦ ?_⟩
  · by_cases h : Even L
    · obtain ⟨k,K⟩ := even.mpr h; simp only [ite_eq_left h] at u ⊢; omega
    · simp only [ite_eq_right h] at u ⊢; omega
  · rw [intersect]; by_cases h : Even L
    · simp only [ite_eq_left h] at u ⊢; omega
    · simp only [ite_eq_right h] at u ⊢; omega
  · by_cases h : q∈A <;> by_cases k : q∈B <;> simp [val,h,k]

private lemma centered {L s : ℤ} (L0 : 0 < L) :
    (∀ j : ℤ, s^2≤(s-L*j)^2) ↔ |2*s|≤L := by
  constructor
  · intro H; rw [abs_le]; constructor
    · by_contra! h; nlinarith only [H (-1),mul_pos L0 (by omega : 0< -2*s-L)]
    · by_contra! h; nlinarith only [H 1,mul_pos L0 (by omega : 0<2*s-L)]
  · intro H j; rw [abs_le] at H; rcases lt_trichotomy j 0 with h|rfl|h
    · have t : L*j≤ -L := by nlinarith only [mul_nonneg L0.le (by omega : 0≤ -j-1)]
      nlinarith only [mul_nonneg (by omega : 0≤ -(L*j)) (by omega : 0≤2*s-L*j)]
    · simp
    · have t : L≤L*j := by nlinarith only [mul_nonneg L0.le (by omega : 0≤j-1)]
      nlinarith only [mul_nonneg (by omega : 0≤L*j) (by omega : 0≤L*j-2*s)]
private lemma box (β z : G) (pos : 0 < β.norm) : z∈mins β (f β z) ↔
    |2*U β.re β.im z|≤β.norm ∧ |2*V β.re β.im z|≤β.norm := by
  let L := β.norm; let a := β.re; let b := β.im
  have norm (r : G) : L*r.norm=(U a b r)^2+(V a b r)^2 := by dsimp [L,a,b,U,V,Zsqrtd.norm_def]; ring
  have le (i j : ℤ) : z.norm≤(z-β*mk i j).norm ↔
      (U a b z)^2+(V a b z)^2≤(U a b z-L*i)^2+(V a b z-L*j)^2 := by
    rw [← mul_le_mul_iff_right₀ pos,norm,norm]
    have O : U a b (z-β*mk i j)=U a b z-L*i := by dsimp [U,a,b,L,mk,Zsqrtd.norm_def]; ring
    have T : V a b (z-β*mk i j)=V a b z-L*j := by dsimp [V,a,b,L,mk,Zsqrtd.norm_def]; ring
    rw [O,T]
  have cl (q : G) : f β (z-β*q)=f β z := eqf.mpr ⟨-q,by ring⟩
  rw [← centered (s:=U β.re β.im z) pos,← centered (s:=V β.re β.im z) pos]
  constructor
  · rintro ⟨_,H⟩; constructor <;> intro k
    · have h := (le k 0).mp (H _ (cl _))
      simp only [mul_zero,sub_zero,add_le_add_iff_right] at h; exact h
    · have h := (le 0 k).mp (H _ (cl _))
      simp only [mul_zero,sub_zero,add_le_add_iff_left] at h; exact h
  · rintro ⟨H,J⟩; refine ⟨rfl,?_⟩; intro w W; obtain ⟨q,T⟩ := eqf.mp W
    have e : w=z-β*mk (-q.re) (-q.im) := by
      rw [show mk (-q.re) (-q.im)= -q from rfl]; linear_combination T
    rw [e]; exact (le _ _).mpr (add_le_add (H _) (J _))
private lemma half {s L : ℤ} (L0 : 0 < L) (h : |2 * s| ≤ L) : 2*(s%L)=L ↔ |2*s|=L := by
  rw [abs_le] at h; by_cases pos : 0≤s
  · rw [Int.emod_eq_of_lt pos (by omega),abs_of_nonneg (by omega)]
  · have S : s%L=s+L := by rw [← Int.add_emod_right s L,Int.emod_eq_of_lt (by omega) (by omega)]
    rw [S,abs_of_nonpos (by omega)]; omega
private lemma corner (β z : G) (N : 0 < β.norm) (M : z ∈ mins β (f β z)) :
    (mins β (f β z)).ncard=4 ↔ 2*z.norm=β.norm := by
  let L := β.norm; let a := β.re; let b := β.im
  have val := geometry a b 1 L (by decide) N (by dsimp [a,b,L,Zsqrtd.norm_def]; ring) β
    (by simp [a]) (by simp [b]) z
  have H := (box β z N).mp M; let u := U a b z; let v := V a b z
  have A : |2*u|≤L := H.1; have B : |2*v|≤L := H.2
  have norm : L*z.norm=u^2+v^2 := by dsimp [L,a,b,u,v,U,V,Zsqrtd.norm_def]; ring
  rw [val]; change (if 2*(u%L)=L then 2 else 1)*(if 2*(v%L)=L then 2 else 1)=4 ↔ _
  have aa : 2*(u%L)=L ↔ |2*u|=L := half N A
  have bb : 2*(v%L)=L ↔ |2*v|=L := half N B
  simp only [aa,bb]
  have eq : (|2*u|=L ∧ |2*v|=L) ↔ 2*z.norm=L := by
    have a2 : |2*u|^2=4*u^2 := by rw [sq_abs]; ring
    have b2 : |2*v|^2=4*v^2 := by rw [sq_abs]; ring
    constructor
    · rintro ⟨U,V⟩; rw [U] at a2; rw [V] at b2; apply mul_left_cancel₀ N.ne'; change L*_=L*L
      nlinarith only [norm,a2,b2]
    · intro E; change 2*z.norm=L at E
      have U := (sq_le_sq₀ (abs_nonneg _) N.le).mpr A
      have V := (sq_le_sq₀ (abs_nonneg _) N.le).mpr B
      constructor <;> apply (sq_eq_sq₀ (abs_nonneg _) N.le).mp <;>
        nlinarith only [norm,a2,b2,U,V,congrArg (L*·) E]
  rw [← eq]; split_ifs <;> simp_all

/-- **One, two or four minimum-norm representatives of a Gaussian residue class.**
For $\beta=a+bi\ne0$, the numbers of residue classes modulo $\beta$ with one, two and four
minimum-norm representatives depend only on $N=a^2+b^2$ and $g=\gcd(|a|,|b|)$; a class with four
minimum-norm representatives has minimum norm exactly $N/2$.

Source: K. Conrad, [*The Gaussian integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf),
Theorem 3.1 and Examples 3.4–3.5, pp. 4–6; quotient diagrams, pp. 16–18.
The multiplicities and sharp equality criterion are derived here. -/
public theorem the_one_two_and_four_nearest_remainders_in_a_gaussian_residue_ring
    (β : GaussianInt) (nonzero : β ≠ 0) :
    let Q := GaussianInt ⧸ Ideal.span {β}; let f := Ideal.Quotient.mk (Ideal.span {β})
    let A (q : Q) := {z : GaussianInt | f z=q ∧ ∀ t, f t=q → z.norm≤t.norm}
    let N := β.norm.natAbs; let g := β.re.gcd β.im
    (∀ q, (A q).ncard∈({1,2,4}:Set ℕ)) ∧
    {q | (A q).ncard=1}.ncard=(if Even N then N-2*g+1 else N) ∧
    {q | (A q).ncard=2}.ncard=(if Even N then 2*g-2 else 0) ∧
    {q | (A q).ncard=4}.ncard=(if Even N then 1 else 0) ∧
    (∀ q z, z∈A q → ((A q).ncard=4 ↔ 2*z.norm=β.norm)) := by
  let g := β.re.gcd β.im; have G0 : 0<g := Nat.pos_of_ne_zero (by
    intro Z; obtain ⟨X,Y⟩ := Int.gcd_eq_zero_iff.mp Z; exact nonzero (Zsqrtd.ext X Y))
  let _ : NeZero g := ⟨G0.ne'⟩
  obtain ⟨a,A⟩ := Int.gcd_dvd_left β.re β.im; obtain ⟨b,B⟩ := Int.gcd_dvd_right β.re β.im
  change β.re=(g:ℤ)*a at A; change β.im=(g:ℤ)*b at B
  let L := g*(a^2+b^2).natAbs; have pos := GaussianInt.norm_pos.mpr nonzero
  have size : (L:ℤ)=g*(a^2+b^2) := by
    dsimp only [L]; rw [Nat.cast_mul,Int.natAbs_of_nonneg (by positivity)]
  have Norm : (L*g:ℕ)=β.norm.natAbs := by
    apply Int.ofNat_injective; change ((L*g:ℕ):ℤ)=(β.norm.natAbs:ℤ)
    rw [Nat.cast_mul,size,Int.natAbs_of_nonneg pos.le]; simp only [Zsqrtd.norm_def,A,B]; ring
  have Lpos : L≠0 := by intro Z; rw [Z,zero_mul] at Norm; omega
  let _ : NeZero L := ⟨Lpos⟩
  let c := β.re.gcdA β.im; let d := β.re.gcdB β.im
  have cert : a*c+b*d=1 := by
    apply mul_left_cancel₀ (by exact_mod_cast G0.ne' : (g:ℤ)≠0)
    have T := Int.gcd_eq_gcd_ab β.re β.im; change (g:ℤ)=β.re*c+β.im*d at T
    rw [A,B] at T; linear_combination -T
  have H := uniform β g L a b c d cert size A B
  dsimp only at H; rw [Norm] at H
  exact ⟨H.2.2.2,H.1,H.2.1,H.2.2.1,fun q z h ↦ by
    change z∈mins β q at h; obtain rfl := h.1.symm; exact corner β z pos h⟩

private lemma small (β z r : G) (C : f β r = f β z) :
    β.norm∣U β.re β.im (r-z) ∧ β.norm∣V β.re β.im (r-z) := by
  obtain ⟨q,H⟩ := eqf.mp C; rw [H]; constructor
  · refine ⟨q.re,?_⟩; dsimp [U,Zsqrtd.norm_def]; ring
  · refine ⟨q.im,?_⟩; dsimp [V,Zsqrtd.norm_def]; ring
private lemma oblong (β : G) (n : ℤ) (H : 0 ≤ n) (B : β.norm < 2 * (n + 1) ^ 2) (r : G)
    (N : 2 * r.norm ≤ β.norm) : -n≤r.re ∧ r.re≤n ∧ -n≤r.im ∧ r.im≤n := by
  have E : r.norm=r.re^2+r.im^2 := by dsimp [Zsqrtd.norm_def]; ring
  have aux (u v : ℤ) (T : r.norm=u^2+v^2) : |u|≤n := by
    by_contra! neg; have K := (sq_le_sq₀ (by omega : 0≤n+1) (abs_nonneg u)).mpr (by omega)
    rw [sq_abs] at K; nlinarith [sq_nonneg v]
  have X := abs_le.mp (aux _ _ E); have Y := abs_le.mp (aux r.im r.re (by rw [E,add_comm]))
  omega

/-- **Nearest and half-norm Gaussian remainders need not coincide.**
For $1+8i$ modulo $2-4i$ there are two nearest representatives. For $37+2i$ modulo
$11+2i$ there are two satisfying the half-norm bound, but just one of them is nearest.

Source: K. Conrad, [*The Gaussian integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf),
Examples 3.4–3.5, pp. 5–6, for the divisions. Exhaustion and minimality are derived here. -/
public theorem the_two_gaussian_divisions_have_different_minimum_remainder_counts :
    let A (β z : GaussianInt) := {r : GaussianInt | β∣r-z ∧ ∀ t, β∣t-z → r.norm≤t.norm}
    let B (β z : GaussianInt) := {r : GaussianInt | β∣r-z ∧ 2*r.norm≤β.norm}
    A ⟨2,-4⟩ ⟨1,8⟩={⟨-1,2⟩,⟨1,-2⟩} ∧
    A ⟨11,2⟩ ⟨37,2⟩={⟨4,-4⟩} ∧ B ⟨11,2⟩ ⟨37,2⟩={⟨4,-4⟩,⟨2,7⟩} := by
  classical
  let a := mk 2 (-4); let b := mk 11 2; let z := mk 1 8; let w := mk 37 2
  have x1 : a∣mk (-1) 2-z := ⟨mk 1 (-1),by decide⟩
  have x2 : a∣mk 1 (-2)-z := ⟨mk 2 (-1),by decide⟩
  have y1 : b∣mk 4 (-4)-w := ⟨mk (-3) 0,by decide⟩
  have y2 : b∣mk 2 7-w := ⟨mk (-3) 1,by decide⟩
  have T (β z : G) : {r : G | β∣r-z ∧ ∀ t, β∣t-z → r.norm≤t.norm}=mins β (f β z) := by
    ext r; simp only [mins,Set.mem_ofPred_eq,eqf]
  have inz (r : G) (C : a∣r-z) (smallN : r.norm≤5) : r=mk (-1) 2 ∨ r=mk 1 (-2) := by
    have bound := oblong a 3 (by decide) (by decide) r (by change 2*r.norm≤20; omega)
    let i : Fin 7 := ⟨(r.re+3).toNat,by omega⟩; let j : Fin 7 := ⟨(r.im+3).toNat,by omega⟩
    have Cert : ∀ u v : Fin 7, let t := mk ((u.val:ℤ)-3) ((v.val:ℤ)-3)
        a.norm∣U a.re a.im (t-z) → a.norm∣V a.re a.im (t-z) → t.norm≤5 →
        t=mk (-1) 2 ∨ t=mk 1 (-2) := by decide +kernel
    have R : mk ((i.val:ℤ)-3) ((j.val:ℤ)-3)=r := Zsqrtd.ext
      (by change ((r.re+3).toNat:ℤ)-3=_; omega)
      (by change ((r.im+3).toNat:ℤ)-3=_; omega)
    have W := Cert i j; dsimp only at W; rw [R] at W
    exact W (small _ _ _ (eqf.mpr C)).1 (small _ _ _ (eqf.mpr C)).2 smallN
  have inw (r : G) (C : b∣r-w) (N : 2*r.norm≤b.norm) : r=mk 4 (-4) ∨ r=mk 2 7 := by
    have bound := oblong b 7 (by decide) (by decide) r N
    let i : Fin 15 := ⟨(r.re+7).toNat,by omega⟩; let j : Fin 15 := ⟨(r.im+7).toNat,by omega⟩
    have Cert : ∀ u v : Fin 15, let t := mk ((u.val:ℤ)-7) ((v.val:ℤ)-7)
        b.norm∣U b.re b.im (t-w) → b.norm∣V b.re b.im (t-w) → 2*t.norm≤b.norm →
        t=mk 4 (-4) ∨ t=mk 2 7 := by decide +kernel
    have R : mk ((i.val:ℤ)-7) ((j.val:ℤ)-7)=r := Zsqrtd.ext
      (by change ((r.re+7).toNat:ℤ)-7=_; omega)
      (by change ((r.im+7).toNat:ℤ)-7=_; omega)
    have W := Cert i j; dsimp only at W; rw [R] at W
    exact W (small _ _ _ (eqf.mpr C)).1 (small _ _ _ (eqf.mpr C)).2 N
  dsimp only; rw [T,T]; constructor
  · ext r; constructor
    · intro H; exact inz r (eqf.mp H.1) (H.2 _ (eqf.mpr x1))
    · rintro (rfl|h)
      · change mk (-1) 2∈mins a (f a z); rw [← eqf.mpr x1]
        exact (box a _ (by decide)).mpr (by decide)
      · obtain rfl := Set.mem_singleton_iff.mp h
        change mk 1 (-2)∈mins a (f a z); rw [← eqf.mpr x2]
        exact (box a _ (by decide)).mpr (by decide)
  · constructor <;> ext r <;> constructor
    · intro H; have small := H.2 _ (eqf.mpr y1); change r.norm≤32 at small
      rcases inw r (eqf.mp H.1) (by change 2*r.norm≤125; omega) with e|e
      · exact e
      · rw [e] at small; contradiction
    · rintro rfl; change mk 4 (-4)∈mins b (f b w); rw [← eqf.mpr y1]
      exact (box b _ (by decide)).mpr (by decide)
    · rintro ⟨C,H⟩; exact inw _ C H
    · rintro (rfl|h)
      · exact ⟨y1,by decide⟩
      · obtain rfl := Set.mem_singleton_iff.mp h; exact ⟨y2,by decide⟩

end MetaMathlibExt
