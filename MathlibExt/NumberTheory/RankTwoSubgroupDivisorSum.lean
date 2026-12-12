/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

/-!
# Counting finite-index subgroups in the integer plane

Intersect with the first axis and project onto the second. Their two positive generators
give the diagonal entries; the lift of the second is unique modulo the first. Thus these
are parameters for subgroups themselves, rather than for bases of subgroups.
-/

namespace MetaMathlibExt
open AddSubgroup
noncomputable section
private abbrev L := ℤ × ℤ
private def hor : ℤ →+ L := AddMonoidHom.inl _ _
private def sndH : L →+ ℤ := AddMonoidHom.snd _ _
private def aGen (H : AddSubgroup L) := (H.comap hor).index
private def bGen (H : AddSubgroup L) := (H.map sndH).index
private lemma intGen (S : AddSubgroup ℤ) : zmultiples (S.index:ℤ) = S := by
  let I : Ideal ℤ := S.toIntSubmodule
  have h := congrArg Submodule.toAddSubgroup (Int.ideal_span_absNorm_eq_self I)
  rw [Ideal.span_singleton_toAddSubgroup_eq_zmultiples,Ideal.absNorm_apply,
    Submodule.cardQuot_apply] at h
  exact h
private lemma diag_prod (H : AddSubgroup L) : aGen H*bGen H=H.index := by
  have sur : Function.Surjective sndH := fun y ↦ ⟨(0,y),rfl⟩
  have axis : hor.range=sndH.ker := by
    ext ⟨x,y⟩; change (∃ z : ℤ, (z,0)=(x,y)) ↔ y=0; simp [eq_comm]
  have h1 : bGen H=(H⊔sndH.ker).index := by
    rw [bGen,AddSubgroup.index_map,sndH.range_eq_top_of_surjective sur,index_top,mul_one]
  have h2 : aGen H=H.relIndex (H⊔sndH.ker) := by
    rw [aGen,AddSubgroup.index_comap,axis,AddSubgroup.relIndex_sup_left]
  rw [h1,h2]; exact AddSubgroup.relIndex_mul_index le_sup_left
private lemma axisMem (H : AddSubgroup L) (z : ℤ) : (z,0)∈H ↔ (aGen H:ℤ) ∣ z := by
  rw [←Int.mem_zmultiples_iff,aGen,intGen]; rfl
private lemma projMem (H : AddSubgroup L) (z : ℤ) : z∈H.map sndH ↔ (bGen H:ℤ) ∣ z := by
  rw [←Int.mem_zmultiples_iff,bGen,intGen]
private def model (a b : ℕ) (r : ℤ) : AddSubgroup L where
  carrier := {p | ∃ k l : ℤ, p.1 = a*k+r*l ∧ p.2 = b*l}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨k,l,h,g⟩ ⟨k',l',h',g'⟩
    exact ⟨k+k',l+l',by change x.1+y.1=_; rw [h,h']; ring,by change x.2+y.2=_; rw [g,g']; ring⟩
  neg_mem' := by
    rintro x ⟨k,l,h,g⟩
    exact ⟨-k,-l,by change -x.1=_; rw [h]; ring,by change -x.2=_; rw [g]; ring⟩
private lemma modelAxis (a b : ℕ) (hb : 0 < b) (r : ℤ) : aGen (model a b r)=a := by
  have eq : (model a b r).comap hor=zmultiples (a:ℤ) := by
    ext x; rw [Int.mem_zmultiples_iff]; change (∃ k l : ℤ, x=_ ∧ 0=_) ↔ _
    constructor
    · rintro ⟨k,l,h,g⟩
      have hl : l=0 := (mul_eq_zero.mp g.symm).resolve_left (by exact_mod_cast hb.ne')
      exact ⟨k,by simpa [hl] using h⟩
    · rintro ⟨k,rfl⟩; exact ⟨k,0,by simp,by simp⟩
  rw [aGen,eq,Int.index_zmultiples,Int.natAbs_natCast]
private lemma modelProj (a b : ℕ) (r : ℤ) : bGen (model a b r)=b := by
  have eq : (model a b r).map sndH=zmultiples (b:ℤ) := by
    ext y; rw [Int.mem_zmultiples_iff]; constructor
    · rintro ⟨⟨x,y⟩,⟨k,l,_,h⟩,rfl⟩; exact ⟨l,h⟩
    · rintro ⟨l,rfl⟩; exact ⟨(r*l,b*l),⟨0,l,by simp,rfl⟩,rfl⟩
  rw [bGen,eq,Int.index_zmultiples,Int.natAbs_natCast]
private lemma model_eq (H : AddSubgroup L) (r : ℤ) (mem : (r, (bGen H : ℤ)) ∈ H) :
    model (aGen H) (bGen H) r=H := by
  ext ⟨x,y⟩; constructor
  · rintro ⟨k,l,h,g⟩
    have ax := (axisMem H ((aGen H:ℤ)*k)).mpr (dvd_mul_right ..)
    have m := H.add_mem ax (H.zsmul_mem mem l)
    convert m using 1; ext <;> simp_all <;> ring
  · intro h
    obtain ⟨l,gl⟩ := (projMem H y).mp ⟨(x,y),h,rfl⟩
    have diff := H.sub_mem h (H.zsmul_mem mem l)
    have ax : (x-r*l,0)∈H := by convert diff using 1; ext <;> simp [gl] <;> ring
    obtain ⟨k,hk⟩ := (axisMem H _).mp ax
    exact ⟨k,l,by change x=_; linarith,gl⟩
private abbrev params (n : ℕ) := Σ a : n.divisors, Fin a.1
private def enumerate (n : ℕ) (hn : 0 < n) (d : params n) : {H : AddSubgroup L // H.index=n} := by
  let a := d.1.val; let b := n/a
  have ha := Nat.pos_of_mem_divisors d.1.prop; have dv := Nat.dvd_of_mem_divisors d.1.prop
  have hb : b*a=n := Nat.div_mul_cancel dv
  exact ⟨model a b d.2,by
    rw [←diag_prod,modelAxis _ _ (Nat.div_pos (Nat.le_of_dvd hn dv) ha) _,
      modelProj,Nat.mul_comm,hb]⟩
private lemma enumBij (n : ℕ) (hn : 0 < n) : Function.Bijective (enumerate n hn) := by
  classical
  constructor
  · rintro ⟨⟨a,ha⟩,i⟩ ⟨⟨b,hb⟩,j⟩ h
    have hA := congrArg (fun T ↦ aGen T.1) h
    have pa := Nat.pos_of_mem_divisors ha; have pb := Nat.pos_of_mem_divisors hb
    have da := Nat.dvd_of_mem_divisors ha; have db := Nat.dvd_of_mem_divisors hb
    have eA := Nat.div_mul_cancel da; have eB := Nat.div_mul_cancel db
    have aa : 0<n/a := Nat.div_pos (Nat.le_of_dvd hn da) pa
    have bb : 0<n/b := Nat.div_pos (Nat.le_of_dvd hn db) pb
    change aGen (model a (n/a) i)=aGen (model b (n/b) j) at hA
    rw [modelAxis _ _ aa,modelAxis _ _ bb] at hA; subst b
    have H := congrArg Subtype.val h
    change model a (n/a) i=model a (n/a) j at H
    have pt : ((i:ℤ),((n/a:ℕ):ℤ)) ∈ model a (n/a) (j:ℤ) := H ▸ ⟨0,1,by simp,by simp⟩
    obtain ⟨k,l,hx,hy⟩ := pt
    have l1 : l=1 := by
      change ((n/a:ℕ):ℤ)=(n/a:ℕ)*l at hy
      nlinarith [show (0:ℤ)<(n/a:ℕ) by exact_mod_cast aa]
    suffices eq : i=j by subst j; rfl
    apply Fin.ext
    change (i:ℕ)=(j:ℕ); change (i:ℤ)=(a:ℤ)*k+j*l at hx
    have ir : (i:ℕ)<a := i.isLt; have jr : (j:ℕ)<a := j.isLt; rw [l1,mul_one] at hx
    have E := congrArg (· % (a:ℤ)) hx; simp only [Int.mul_add_emod_self_left] at E
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast ir),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast jr)] at E
    exact_mod_cast E
  · rintro ⟨H,hH⟩; let a := aGen H; let b := bGen H
    have ab : a*b=n := (diag_prod H).trans hH
    have pa : 0<a := Nat.pos_of_ne_zero fun e ↦ by simp [e] at ab; omega
    have pb : 0<b := Nat.pos_of_ne_zero fun e ↦ by simp [e] at ab; omega
    have dv : a ∣ n := ⟨b,ab.symm⟩
    obtain ⟨⟨w,y⟩,mem,hy⟩ := (projMem H b).mpr (dvd_refl _)
    change y=(b:ℤ) at hy; subst y
    let r := w%(a:ℤ)
    have ax := (axisMem H ((a:ℤ)*(w/a))).mpr (dvd_mul_right ..)
    have rm : (r,(b:ℤ))∈H := by
      convert H.sub_mem mem ax using 1; ext <;> simp [r,Int.emod_def]
    let j : Fin a := ⟨r.toNat, by
      have := Int.emod_lt_of_pos w (show (0:ℤ)<a by exact_mod_cast pa)
      dsimp [r]; omega⟩
    refine ⟨⟨⟨a,Nat.mem_divisors.mpr ⟨dv,hn.ne'⟩⟩,j⟩,Subtype.ext ?_⟩
    change model a (n/a) (j:ℤ)=H
    rw [←ab,Nat.mul_div_cancel_left _ pa,show (j:ℤ)=r by
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast pa.ne'))]
    exact model_eq H r rm

/-- **The number of rank-two integer sublattices of positive index is the divisor sum.**
Each index-$n$ subgroup is counted once, without choosing an ordered basis as part of the data.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §1.3,
Theorem 1.12, pp. 9–10,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf>. -/
public theorem rank_two_integer_sublattices_of_index_eq_divisor_sum {n : ℕ} (hn : 0 < n) :
    Finite {H : AddSubgroup (ℤ × ℤ) // H.index = n} ∧
      Nat.card {H : AddSubgroup (ℤ × ℤ) // H.index = n} = ∑ d ∈ n.divisors, d := by
  let e := Equiv.ofBijective _ (enumBij n hn)
  refine ⟨Finite.of_equiv _ e,?_⟩
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma]
  simpa only [Fintype.card_fin] using Finset.sum_coe_sort n.divisors (fun a ↦ a)

end
end MetaMathlibExt
