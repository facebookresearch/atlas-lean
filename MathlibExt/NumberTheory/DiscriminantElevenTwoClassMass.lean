/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.Order
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open scoped Quaternion Pointwise
open QuaternionAlgebra
namespace MetaMathlibExt
namespace ElevenClassMass

private abbrev Q := ℍ[ℚ,(-1:ℚ),(-11:ℚ)]
private abbrev V := Fin 4 → ℤ
private def G (a b : ℚ) : Q := ⟨a,b,0,0⟩
private def B : Q := ⟨1/2,0,1/2,0⟩
private def iQ := G 0 1
private def vmap (v : V) := G (v 0) (v 1)+B*G (v 2) (v 3)
private def oLin : V →ₗ[ℤ] Q where
  toFun := vmap
  map_add' x y := by apply QuaternionAlgebra.ext <;> simp [vmap,G,B] <;> ring
  map_smul' t x := by apply QuaternionAlgebra.ext <;> simp [vmap,G,B,zsmul_eq_mul] <;> ring
/-- The order with basis one, i, half of one plus j, and its right product with i. -/
public noncomputable def order : Submodule ℤ ℍ[ℚ,(-1:ℚ),(-11:ℚ)] := LinearMap.range oLin
private lemma om (v : V) : vmap v ∈ order := ⟨v,rfl⟩
private lemma gO (a b : ℤ) : G a b ∈ order := ⟨![a,b,0,0],by ext <;> simp [oLin,vmap,G,B]⟩
private lemma bO : B ∈ order := ⟨![0,0,1,0],by ext <;> norm_num [oLin,vmap,G,B]⟩
private lemma oMul (x y : V) : vmap x*vmap y=
    vmap ![1*x 0*y 0-1*x 1*y 1-1*x 1*y 3-3*x 2*y 2-3*x 3*y 3,
    1*x 0*y 1+1*x 1*y 0+1*x 1*y 2-3*x 2*y 3+3*x 3*y 2,
    1*x 0*y 2+1*x 1*y 3+1*x 2*y 0+1*x 2*y 2-1*x 3*y 1,
    1*x 0*y 3-1*x 1*y 2+1*x 2*y 1+1*x 2*y 3+1*x 3*y 0] := by
  ext <;> simp [vmap,G,B] <;> ring
private lemma order_full : IsOrder order where
  one_mem := by convert gO 1 0 using 1; ext <;> norm_num [G]
  mul_mem := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,(oMul x y).symm⟩
  fg := by simp [order]
  spanTop := by
    apply top_unique; intro x _; let L := Submodule.span ℚ (order : Set Q)
    have h (v : V) : vmap v ∈ L := Submodule.subset_span (om v)
    have H := L.add_mem (L.add_mem (L.smul_mem (x.re-x.imJ) (h ![1,0,0,0]))
      (L.smul_mem (x.imI+x.imK) (h ![0,1,0,0]))) (L.add_mem
      (L.smul_mem (2*x.imJ) (h ![0,0,1,0])) (L.smul_mem (-2*x.imK) (h ![0,0,0,1])))
    convert H using 1; ext <;> simp [vmap,G,B] <;> ring
private def N (x : Q) := x.re^2+x.imI^2+11*x.imJ^2+11*x.imK^2
private def T (x : Q) := x.imJ^2+x.imK^2
private lemma nm (x y : Q) : N (x*y)=N x*N y := by simp [N]; ring
private lemma pos {x : Q} (hx : x ≠ 0) : 0 < N x := by
  contrapose! hx; unfold N at hx; ext <;> change _=0 <;>
    nlinarith [sq_nonneg x.re,sq_nonneg x.imI,sq_nonneg x.imJ,sq_nonneg x.imK]
private lemma tin {x : Q} : 0≤T x := by dsimp [T]; positivity
private lemma nO {x : Q} (hx : x ∈ order) : ∃ k : ℕ, 4*N x=k ∧ ∃ j : ℕ, 4*T x=j := by
  obtain ⟨v,rfl⟩ := hx
  let a := 2*v 0+v 2; let b := 2*v 1+v 3; let t := v 2^2+v 3^2
  have ht : 0≤t := by dsimp [t]; positivity
  have hn : 0≤a^2+b^2+11*t := by positivity
  refine ⟨(a^2+b^2+11*t).toNat,?_,t.toNat,?_⟩ <;>
    rw [←Int.cast_natCast (R:=ℚ),Int.toNat_of_nonneg (by assumption)] <;>
    simp [a,b,t,N,T,oLin,vmap,G,B] <;> ring
private lemma denom (L : Submodule ℤ Q) (hL : L.FG) :
    ∃ d : ℕ, d≠0 ∧ ∀ x ∈ L, (d:ℤ) • x ∈ order := by
  induction L,hL using Submodule.fg_induction with
  | singleton x =>
    obtain ⟨d,hd,hx⟩ := exists_natCast_smul_mem_of_mem_span (Λ:=order) (y:=x)
      (by rw [order_full.spanTop]; trivial)
    refine ⟨d,hd,?_⟩; intro y hy; obtain ⟨n,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_comm]; exact order.smul_mem _ hx
  | sup A B _ _ ha hb =>
    obtain ⟨a,ha,m⟩ := ha; obtain ⟨b,hb,n⟩ := hb
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩; intro x hx; obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [smul_add,Nat.cast_mul]; apply order.add_mem
    · rw [mul_comm,mul_smul]; exact order.smul_mem _ (m _ hy)
    · rw [mul_smul]; exact order.smul_mem _ (n _ hz)
private lemma least (L : Submodule ℤ Q) (fg : L.FG) (f : Q → ℚ)
    (hf : ∀ x ∈ order, ∃ n : ℕ, 4 * f x = n) (sc : ∀ (d : ℕ) x, f ((d : ℤ) • x) = (d : ℚ) ^ 2 * f x)
    (non : ∃ x ∈ L, 0 < f x) : ∃ x ∈ L, 0 < f x ∧ ∀ y ∈ L, 0 < f y → f x ≤ f y := by
  classical
  obtain ⟨d,hd,H⟩ := denom L fg
  let P (n : ℕ) := ∃ y ∈ L, 0<f y ∧ 4*f ((d:ℤ) • y)=n
  have ex : ∃ n, P n := by
    obtain ⟨y,hy,hn⟩ := non; obtain ⟨n,h⟩ := hf _ (H _ hy); exact ⟨n,y,hy,hn,h⟩
  obtain ⟨y,hy,hp,he⟩ := Nat.find_spec ex; refine ⟨y,hy,hp,?_⟩
  intro w hw nz; obtain ⟨n,hn⟩ := hf _ (H _ hw)
  have lo : (Nat.find ex:ℚ)≤n := by exact_mod_cast (Nat.find_min' ex ⟨w,hw,nz,hn⟩)
  rw [←he,←hn,sc,sc] at lo
  have dpos : (0:ℚ)<d := by exact_mod_cast Nat.pos_of_ne_zero hd
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos dpos)).mp
    (by linarith)
private lemma inv {x : Q} (hx : x ≠ 0) : ∃ u : Qˣ, u.val = x := by
  let y : Q := ⟨x.re/N x,-x.imI/N x,-x.imJ/N x,-x.imK/N x⟩; have nz := (pos hx).ne'
  exact ⟨⟨x,y,by ext <;> simp [y] <;> field_simp <;> dsimp [N] <;> ring,
    by ext <;> simp [y] <;> field_simp <;> dsimp [N] <;> ring⟩,rfl⟩
@[expose] public def left (x : ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)]) :
    ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] →ₗ[ℤ] ℍ[ℚ,(-1 : ℚ),(-11 : ℚ)] where
  toFun := (x*·)
  map_add' := mul_add x
  map_smul' _ _ := mul_smul_comm ..
private def stable (L : Submodule ℤ Q) := ∀ x ∈ L, ∀ y ∈ order,x*y ∈ L
private lemma normalizeL (L : Submodule ℤ Q) (fg : L.FG) (hn : L ≠ ⊥) (st : stable L) :
    ∃ (u : Qˣ) (K : Submodule ℤ Q), K.FG ∧ stable K ∧ order≤K ∧
      (∀ x ∈ K, x≠0 → 1≤N x) ∧ L=K.map (left u.val) := by
  obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨y,hy,hp,min⟩ := least L fg N (fun _ h => (nO h).imp fun n h => h.1)
    (fun d x => by simp [N,zsmul_eq_mul]; ring) ⟨x,hx,pos nz⟩
  obtain ⟨u,rfl⟩ := inv (x:=y) (by rintro rfl; norm_num [N] at hp)
  let K := L.map (left (↑u⁻¹)); have oneK : (1:Q) ∈ K := ⟨_,hy,u.inv_mul⟩
  have s : stable K := by rintro _ ⟨x,hx,rfl⟩ y hy; exact ⟨_,st _ hx _ hy,mul_assoc .. |>.symm⟩
  refine ⟨u,K,fg.map _,s,fun a ha => by simpa using s _ oneK _ ha,?_,?_⟩
  · rintro z ⟨w,hw,rfl⟩ ne; change 1≤N ((↑u⁻¹:Q)*w)
    have h : (u:Q)*((↑u⁻¹:Q)*w)=w := by simp
    have ineq := min w hw (pos (by rintro rfl; apply ne; exact map_zero _))
    rw [←h,nm] at ineq; exact (le_mul_iff_one_le_right hp).mp ineq
  · ext z; constructor
    · intro hz; exact ⟨(↑u⁻¹:Q)*z,⟨_,hz,rfl⟩,by change (u:Q)*((↑u⁻¹:Q)*z)=z; simp⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩; change (u:Q)*((↑u⁻¹:Q)*w) ∈ L; simpa


private def distG (x y : Q) := G (x.re-y.re) (x.imI-y.imI)
private def roundZ (a : ℚ) := ⌊a+1/2⌋
private lemma round_bound (x : ℚ) : |x-roundZ x|≤1/2 := by
  rw [abs_le]; have a := Int.floor_le (x+1/2); have b := Int.lt_floor_add_one (x+1/2)
  unfold roundZ; constructor <;> linarith
private def corr (x : Q) := G (roundZ x.re) (roundZ x.imI)
private lemma norm_small {K : Submodule ℤ Q} (le : order ≤ K) (min : ∀ x ∈ K, x ≠ 0 → 1 ≤ N x)
    {x : Q} (hx : x ∈ K) (zero : T x = 0) : ∃ a b : ℤ, x = G a b := by
  have hj : x.imJ=0 := by dsimp [T] at zero; nlinarith [sq_nonneg x.imK]
  have hk : x.imK=0 := by dsimp [T] at zero; nlinarith [sq_nonneg x.imJ]
  use roundZ x.re,roundZ x.imI; by_contra ne
  have h := min (x-corr x) (K.sub_mem hx (le (gO ..))) (sub_ne_zero.mpr ne)
  have B (x : ℚ) : (x-roundZ x)^2≤1/4 := by
    have := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℚ)≤1/2) |>.mpr (round_bound x)
    norm_num [sq_abs] at this ⊢; exact this
  dsimp [N,corr,G] at h; rw [hj,hk] at h; linarith only [B x.re,B x.imI,h]
private def quotRe (x y : Q) := (x.imJ*y.imJ+x.imK*y.imK)/T y
private def quotIm (x y : Q) := (x.imJ*y.imK-x.imK*y.imJ)/T y
private lemma remT (x y : Q) (hp : 0 < T y) (a b : ℚ) :
    T (x-y*G a b)=T y*((quotRe x y-a)^2+(quotIm x y-b)^2) := by
  have nz := hp.ne'; dsimp [T,quotRe,quotIm,G] at *; field_simp; ring
private lemma reduceK {K : Submodule ℤ Q} (fg : K.FG) (st : stable K) (le : order ≤ K)
    (min : ∀ x ∈ K, x ≠ 0 → 1 ≤ N x) : ∃ y ∈ K, |y.re| ≤ 1 / 2 ∧ |y.imI| ≤ 1 / 2 ∧ 0 < T y ∧
      ∀ x, x ∈ K ↔ ∃ a b c d : ℤ, x=G a b+y*G c d := by
  obtain ⟨z,hz,nz,small⟩ := least K fg T (fun x h => (nO h).choose_spec.2)
    (fun d x => by simp [T,zsmul_eq_mul]; ring) ⟨B,le bO,by norm_num [T,B]⟩
  let y := z-corr z; have hy : y ∈ K := K.sub_mem hz (le (gO ..))
  have eq : T y=T z := by simp [T,y,corr,G]
  change ∃ y ∈ K, _
  refine ⟨y,hy,round_bound _,round_bound _,eq.symm ▸ nz,?_⟩; intro x; constructor
  · intro hx; let a := roundZ (quotRe x y); let b := roundZ (quotIm x y)
    let v := x-y*G a b; have hv : v ∈ K := K.sub_mem hx (st _ hy _ (gO ..))
    have tv : T v=0 := by
      by_contra ne; have hh := small _ hv (lt_of_le_of_ne tin (Ne.symm ne))
      rw [←eq] at hh; have hr := remT x y (eq.symm ▸ nz) a b
      have bound (x : ℚ) : (x-roundZ x)^2≤1/4 := by
        have H := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℚ)≤1/2)).mpr (round_bound x)
        norm_num [sq_abs] at H ⊢; exact H
      have H : (quotRe x y-a)^2+(quotIm x y-b)^2<1 := by
        linarith [bound (quotRe x y),bound (quotIm x y)]
      exact hh.not_gt (hr.trans_lt ((mul_lt_mul_of_pos_left H (eq.symm ▸ nz)).trans_eq (mul_one _)))
    obtain ⟨u,w,H⟩ := norm_small le min hv tv; exact ⟨u,w,a,b,sub_eq_iff_eq_add.mp H⟩
  · rintro ⟨a,b,c,d,rfl⟩; exact K.add_mem (le (gO ..)) (st _ hy _ (gO ..))
private def candidate (a b c d : ℤ) := (B-G a b)*G (c/(c^2+d^2:ℚ)) (-(d:ℚ)/(c^2+d^2))
private lemma smallChoices {K : Submodule ℤ Q} (le : order ≤ K)
    (min : ∀ x ∈ K, x ≠ 0 → 1 ≤ N x) {y : Q} (hy : y ∈ K)
    (hR : |y.re| ≤ 1 / 2) (hI : |y.imI| ≤ 1 / 2)
    (nz : 0 < T y) (gen : ∀ x, x ∈ K ↔ ∃ a b c d : ℤ, x = G a b + y * G c d) :
    ∃ a b c d : ℤ, (-2≤a ∧ a≤2) ∧ (-2≤b ∧ b≤2) ∧ (-2≤c ∧ c≤2) ∧ (-2≤d ∧ d≤2) ∧
      y=candidate a b c d := by
  obtain ⟨a,b,c,d,h⟩ := (gen B).mp (le bO)
  have J : (1/2:ℚ)=y.imJ*c+y.imK*d := by
    simpa [G,B] using congrArg QuaternionAlgebra.imJ h
  have V : (0:ℚ)= -(y.imJ*d)+y.imK*c := by
    simpa [G,B] using congrArg QuaternionAlgebra.imK h
  have R : (1/2:ℚ)=a+(y.re*c+ -(y.imI*d)) := by
    simpa [G,B] using congrArg QuaternionAlgebra.re h
  have U : (0:ℚ)=b+(y.re*d+y.imI*c) := by
    simpa [G,B] using congrArg QuaternionAlgebra.imI h
  have id : T y*((c:ℚ)^2+d^2)=1/4 := by
    dsimp [T]; nlinarith only [congrArg (·^2) J,congrArg (·^2) V]
  have nc : (c:ℚ)^2+d^2≠0 := by intro z; rw [z,mul_zero] at id; norm_num at id
  have ny := min y hy (by rintro rfl; norm_num [T] at nz)
  have sqR := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℚ)≤1/2)).mpr hR
  have sqI := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℚ)≤1/2)).mpr hI
  rw [sq_abs] at sqR sqI; have tl : 1/2≤11*T y := by dsimp [N,T] at *; linarith
  have cd : (c:ℚ)^2+d^2≤11/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr tl)
      (add_nonneg (sq_nonneg (c:ℚ)) (sq_nonneg (d:ℚ))),id]
  have cb : -2≤c ∧ c≤2 := by
    have cc : c^2<6 := by exact_mod_cast (show (c:ℚ)^2<6 by linarith [sq_nonneg (d:ℚ)])
    constructor <;> nlinarith
  have db : -2≤d ∧ d≤2 := by
    have dd : d^2<6 := by exact_mod_cast (show (d:ℚ)^2<6 by linarith [sq_nonneg (c:ℚ)])
    constructor <;> nlinarith
  have bd (z : ℤ) (hz : -2≤z ∧ z≤2) (r : ℚ) (hr : |r|≤1/2) : |(z:ℚ)*r|≤1 := by
    rw [abs_mul]; have zz : |(z:ℚ)|≤2 := by rw [abs_le]; exact_mod_cast hz
    exact (mul_le_mul zz hr (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have Hr := abs_le.mp (bd c cb y.re hR); have Hi := abs_le.mp (bd d db y.imI hI)
  have Hs := abs_le.mp (bd d db y.re hR); have Ht := abs_le.mp (bd c cb y.imI hI)
  have ab : -2≤a ∧ a≤2 := by
    have l : (-3:ℤ)<a := by exact_mod_cast (show (-3:ℚ)<a by linarith [R,Hr.1,Hr.2,Hi.1,Hi.2])
    have u : a<(3:ℤ) := by exact_mod_cast (show (a:ℚ)<3 by linarith [R,Hr.1,Hr.2,Hi.1,Hi.2])
    omega
  have bb : -2≤b ∧ b≤2 := by
    exact_mod_cast (show (-2:ℚ)≤b ∧ (b:ℚ)≤2 by
      constructor <;> linarith [U,Hs.1,Hs.2,Ht.1,Ht.2])
  refine ⟨a,b,c,d,ab,bb,cb,db,?_⟩
  have g : G (c:ℚ) d*G (c/(c^2+d^2:ℚ)) (-(d:ℚ)/(c^2+d^2))=1 := by
    ext <;> simp [G] <;> field_simp; ring
  rw [candidate,show B-G a b=y*G c d from sub_eq_iff_eq_add'.mpr h,mul_assoc,g,mul_one]


private def bas : Bool → Fin 4 → Q := fun h => if h then
  ![⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨-1/2, 1, 1/2, 0⟩, ⟨1, 1/2, 0, 1/2⟩] else
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨1/2, 0, 1/2, 0⟩, ⟨0, 1/2, 0, -1/2⟩]
private def lin (b : Fin 4 → Q) : V →ₗ[ℤ] Q := ∑ j, (LinearMap.proj j).smulRight (b j)
private lemma lin_spec (b : Fin 4 → Q) (v : V) : lin b v=∑ j, v j • b j := by simp [lin]
/-- The principal representative and the right ideal generated by two and one plus iβ. -/
public noncomputable def rep (b : Bool) : Submodule ℤ ℍ[ℚ,(-1:ℚ),(-11:ℚ)] := (lin (bas b)).range
private def sys (y : Q) : Fin 4 → Q := ![1,iQ,y,y*iQ]
private lemma spanSys (y : Q) (v : V) : lin (sys y) v=G (v 0) (v 1)+y*G (v 2) (v 3) := by
  ext <;> simp [lin_spec,sys,iQ,G,Fin.sum_univ_four,zsmul_eq_mul] <;> ring
private abbrev Id := Fin 4 → Fin 5
private def code (v : Id) (i : Fin 4) := ((v i).val:ℤ)-2
private def cand (v : Id) := candidate (code v 0) (code v 1) (code v 2) (code v 3)
private def xy (y x : Q) : Fin 4 → ℚ :=
  let c := quotRe x y; let d := quotIm x y
  ![x.re-(y*G c d).re,x.imI-(y*G c d).imI,c,d]
private lemma readback (y : Q) (nz : 0 < T y) (a b c d : ℤ) :
    xy y (G a b+y*G c d)= ![(a:ℚ),(b:ℚ),c,d] := by
  have ne : y.imJ^2+y.imK^2 ≠ 0 := nz.ne'
  have A : quotRe (G a b+y*G c d) y=c := by
    dsimp [quotRe,T,G]; field_simp [ne]; ring
  have D : quotIm (G a b+y*G c d) y=d := by
    dsimp [quotIm,T,G]; field_simp [ne]; ring
  funext i; dsimp only [xy]; rw [A,D]; fin_cases i <;> simp [G]
private def integral (r : ℚ) := (r.num:ℚ)=r
private instance decIntegral (x : ℚ) : Decidable (integral x) := by unfold integral; infer_instance
private def good (v : Id) : Bool :=
  decide (let y := cand v; |y.re|≤1/2 ∧ |y.imI|≤1/2 ∧ 1≤N y ∧
    ∀ i, integral (xy y (y*B) i))
private def tag (v : Id) : Bool := (code v 2)^2+(code v 3)^2=4
private def params (v : Id) : V := match v 0,v 1,v 2,v 3 with
  | 2,1,0,2 => ![0, -1, -1, 0]
  | 2,1,2,0 => ![0, -1, 0, -1]
  | 2,1,2,4 => ![0, -1, 0, 0]
  | 2,1,4,2 => ![0, -1, 0, 0]
  | 2,2,1,2 => ![-1, 0, 0, 0]
  | 2,2,2,1 => ![-1, 0, 0, 0]
  | 2,2,2,3 => ![-1, 0, 0, 0]
  | 2,2,3,2 => ![-1, 0, 0, 0]
  | 2,3,0,2 => ![0, -1, 0, 0]
  | 2,3,2,0 => ![0, -1, 0, 0]
  | 2,3,2,4 => ![0, -1, 0, -1]
  | 2,3,4,2 => ![0, -1, -1, 0]
  | 3,1,0,2 => ![-1, 0, 0, 0]
  | 3,1,2,0 => ![-1, 0, -1, 0]
  | 3,1,2,4 => ![-1, 0, 0, 0]
  | 3,1,4,2 => ![-1, 0, 0, -1]
  | 3,2,1,2 => ![-1, 0, 0, 0]
  | 3,2,2,1 => ![-1, 0, 0, 0]
  | 3,2,2,3 => ![-1, 0, 0, 0]
  | 3,2,3,2 => ![-1, 0, 0, 0]
  | 3,3,0,2 => ![-1, 0, 0, -1]
  | 3,3,2,0 => ![-1, 0, 0, 0]
  | 3,3,2,4 => ![-1, 0, -1, 0]
  | 3,3,4,2 => ![-1, 0, 0, 0]
  | _,_,_,_ => 0
private def mults (v : Id) : Q := ((if tag v then 1/2 else 1 : ℚ)) • lin (sys (cand v)) (params v)
private def boc (b : Bool) (x : Q) : Fin 4 → ℚ :=
  if b then
     ![(1/2)*x.re+(1/2)*x.imJ+(-1)*x.imK,
      (1/2)*x.imI+(-1)*x.imJ+(-1/2)*x.imK, (2)*x.imJ, (2)*x.imK]
  else ![(1)*x.re+(-1)*x.imJ, (1)*x.imI+(1)*x.imK, (2)*x.imJ, (-2)*x.imK]
private def inverse (x : Q) : Q := ⟨x.re/N x,-x.imI/N x,-x.imJ/N x,-x.imK/N x⟩
private def coF (v : Id) (i : Fin 4) : V := fun j => (xy (cand v) (mults v*bas (tag v) i) j).num
private def coB (v : Id) (i : Fin 4) : V :=
  fun j => (boc (tag v) (inverse (mults v)*sys (cand v) i) j).num
private def shortList : Fin 24 → Id := ![![2,1,0,2],
    ![2,1,2,0],
    ![2,1,2,4],
    ![2,1,4,2],
    ![2,2,1,2],
    ![2,2,2,1],
    ![2,2,2,3],
    ![2,2,3,2],
    ![2,3,0,2],
    ![2,3,2,0],
    ![2,3,2,4],
    ![2,3,4,2],
    ![3,1,0,2],
    ![3,1,2,0],
    ![3,1,2,4],
    ![3,1,4,2],
    ![3,2,1,2],
    ![3,2,2,1],
    ![3,2,2,3],
    ![3,2,3,2],
    ![3,3,0,2],
    ![3,3,2,0],
    ![3,3,2,4],
    ![3,3,4,2]]
private lemma validIndex (v : Id) (h : good v = true) : ∃ j, v = shortList j :=
  (by decide +kernel : ∀ v : Id, good v=true → ∃ j, v=shortList j) v h
private lemma lattCert (v : Id) (hv : good v = true) (i : Fin 4) :
      lin (sys (cand v)) (coF v i)=mults v*bas (tag v) i ∧
      sys (cand v) i=mults v*lin (bas (tag v)) (coB v i) := by
  obtain ⟨j,rfl⟩ := validIndex v hv; clear hv
  constructor <;> apply QuaternionAlgebra.ext <;> revert j i <;> decide +kernel
private lemma reduced_type (K : Submodule ℤ Q) (fg : K.FG) (st : stable K) (le : order ≤ K)
    (min : ∀ x ∈ K, x ≠ 0 → 1 ≤ N x) : ∃ (t : Bool) (u : Qˣ), K = (rep t).map (left u.val) := by
  obtain ⟨y,hy,hR,hI,nz,eq⟩ := reduceK fg st le min
  obtain ⟨a,b,c,d,ha,hb,hc,hd,ey⟩ := smallChoices le min hy hR hI nz eq
  have enc (a : ℤ) (h : -2≤a ∧ a≤2) : ∃ i : Fin 5, a=(i.val:ℤ)-2 :=
    ⟨⟨(a+2).toNat,by omega⟩,by change a=((a+2).toNat:ℤ)-2; omega⟩
  obtain ⟨a,rfl⟩ := enc a ha; obtain ⟨b,rfl⟩ := enc b hb
  obtain ⟨c,rfl⟩ := enc c hc; obtain ⟨d,rfl⟩ := enc d hd
  let v : Id := ![a,b,c,d]; change y=cand v at ey; subst y
  have H : good v=true := by
    apply decide_eq_true; refine ⟨hR,hI,min _ hy (by rintro h; rw [h] at nz; norm_num [T] at nz),?_⟩
    obtain ⟨t,u,z,w,h⟩ := (eq _).mp (st _ hy B bO)
    intro i
    rw [h,congrFun (readback _ nz t u z w) i]
    fin_cases i <;> simp [integral]
  have unit : mults v≠0 := by
    have pos := (by decide +kernel : ∀ v : Id, good v=true → 0<N (mults v)) v H
    intro e; rw [e] at pos; norm_num [N] at pos
  obtain ⟨u,eu⟩ := inv unit
  have ka : K=(lin (sys (cand v))).range := by
    ext x; rw [eq]; constructor
    · rintro ⟨a,b,c,d,rfl⟩; exact ⟨![a,b,c,d],spanSys ..⟩
    · rintro ⟨z,rfl⟩; exact ⟨_,_,_,_,spanSys ..⟩
  refine ⟨tag v,u,?_⟩; rw [ka,eu]; apply le_antisymm
  · rintro _ ⟨x,rfl⟩; refine ⟨_,⟨∑ i, x i • coB v i,rfl⟩,?_⟩
    change mults v*lin (bas (tag v)) _ = _
    rw [map_sum,Finset.mul_sum,lin_spec (sys _)]; apply Finset.sum_congr rfl; intro i _
    rw [map_smul,mul_smul_comm,(lattCert v H i).2]
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩; refine ⟨∑ i, x i • coF v i,?_⟩
    change _=mults v*lin _ x; rw [map_sum,lin_spec (bas _),Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; rw [map_smul,(lattCert v H i).1,mul_smul_comm]
private lemma classify (L : Submodule ℤ Q) (hn : L ≠ ⊥) (fg : L.FG) (hs : stable L) :
    ∃ (t : Bool) (u : Qˣ), L=(rep t).map (left u.val) := by
  obtain ⟨u,K,hK,st,le,mi,eq⟩ := normalizeL L fg hn hs
  obtain ⟨t,v,rfl⟩ := reduced_type K hK st le mi
  use t,u*v; rw [eq]; ext x; constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩; exact ⟨y,hy,mul_assoc ..⟩
  · rintro ⟨y,hy,rfl⟩; exact ⟨v.val*y,⟨y,hy,rfl⟩,(mul_assoc ..).symm⟩


private lemma norm_int {M : Submodule ℤ Q} (hM : IsOrder M) {x : Q} (hx : x ∈ M) :
    ∃ n : ℤ, N x=n := by
  obtain ⟨d,hd,den⟩ := denom M hM.fg
  have px (k : ℕ) : x^k ∈ M := by
    induction k with
    | zero => simpa using hM.one_mem
    | succ k ih => simpa [pow_succ] using hM.mul_mem ih hx
  have np (k : ℕ) : N (x^k)=N x^k := by
    induction k with
    | zero => norm_num [N]
    | succ k ih => rw [pow_succ,pow_succ,nm,ih]
  have bound (k : ℕ) : (N x).den^k≤4*d^2 := by
    obtain ⟨n,e,_⟩ := nO (den _ (px k)); have sc : 4*(d:ℚ)^2*(N x)^k=n := by
      rw [←np,←e]; simp [N,zsmul_eq_mul]; ring
    have ne : (d:ℚ)≠0 := by exact_mod_cast hd
    have eq : (N x)^k=Rat.divInt n (4*(d:ℤ)^2) := by
      rw [Rat.divInt_eq_div]; push_cast
      apply (eq_div_iff (by positivity)).mpr; linarith only [sc]
    have h := Rat.den_dvd n (4*(d:ℤ)^2); rw [←eq,Rat.den_pow] at h
    exact Nat.le_of_dvd (by positivity) (by exact_mod_cast h)
  refine ⟨(N x).num,((Rat.den_eq_one_iff _).mp ?_).symm⟩; have := (N x).den_pos
  by_contra h; exact (bound _).not_gt (Nat.lt_pow_self (show 1<(N x).den by omega))
private lemma maximal : IsMaximalOrder order := by
  refine ⟨order_full,fun M hm le => le_antisymm ?_ le⟩; intro x hx
  obtain ⟨n,hn⟩ := norm_int hm hx
  have dot (v : V) : ∃ n : ℤ, N (x+vmap v)-N x-N (vmap v)=n := by
    have h := le (om v); obtain ⟨b,hb⟩ := norm_int hm (M.add_mem hx h)
    obtain ⟨c,hc⟩ := norm_int hm h
    exact ⟨b-n-c,by rw [hb,hc,hn]; push_cast; rfl⟩
  obtain ⟨a,ha⟩ := dot ![1,0,0,0]; obtain ⟨b,hb⟩ := dot ![0,1,0,0]
  obtain ⟨c,hc⟩ := dot ![0,0,1,0]; obtain ⟨d,hd⟩ := dot ![0,0,0,1]
  unfold N at hn
  have eA : (a:ℚ)=2*x.re := by
    norm_num [vmap,G,B,N] at ha
    linarith only [ha]
  have eB : (b:ℚ)=2*x.imI := by
    norm_num [vmap,G,B,N] at hb
    linarith only [hb]
  have eC : (c:ℚ)=x.re+11*x.imJ := by
    norm_num [vmap,G,B,N] at hc
    linarith only [hc]
  have eD : (d:ℚ)=x.imI-11*x.imK := by
    norm_num [vmap,G,B,N] at hd
    linarith only [hd]
  let R := 2*c-a; let S := 2*d-b
  have eq : R^2+S^2=11*(4*n-a^2-b^2) := by
    exact_mod_cast (show ((R:ℚ)^2+(S:ℚ)^2)=11*(4*(n:ℚ)-(a:ℚ)^2-(b:ℚ)^2) by
      dsimp [R,S]; push_cast; rw [eA,eB,eC,eD,←hn]; ring)
  have res := congrArg (Int.castRingHom (ZMod 11)) eq
  simp only [map_add,map_pow,map_mul,map_sub,map_ofNat,show (11:ZMod 11)=0 by decide,
    zero_mul,eq_intCast] at res
  have H := (by decide +kernel : ∀ x y : ZMod 11, x^2+y^2=0 → x=0 ∧ y=0) _ _ res
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H.1
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp H.2
  change 2*c-a=11*u at hu; change 2*d-b=11*v at hv
  have huQ : 2*(c:ℚ)-a=11*u := by exact_mod_cast hu
  have h₁ : (2:ℚ)*x.imJ=u := by linarith only [eA,eC,huQ]
  have h₂ : -2*x.imK=v := by linarith only [eB,eD,show 2*(d:ℚ)-b=11*v by exact_mod_cast hv]
  refine ⟨![c-6*u,d-6*v,u,v],?_⟩; apply QuaternionAlgebra.ext <;> simp [oLin,vmap,G,B] <;> linarith
private def dc (t : Bool) : ℕ := if t then 2 else 1
private def genU (t : Bool) : Q := if t then ⟨1/2,-1/4,0,-1/4⟩ else iQ
private def size (t : Bool) := if t then 6 else 4
private def elemU (t : Bool) (j : Fin (size t)) := genU t^j.val
private def stab (t : Bool) := {u : Qˣ // (rep t).map (left u.val)=rep t}
private lemma basis_mem (b : Bool) (i : Fin 4) : bas b i ∈ rep b := by
  refine ⟨Pi.single i 1,?_⟩; simp [lin_spec,Pi.single_apply,ite_smul]
private lemma rep0 : rep false=order := by
  have eq : lin (bas false)=oLin := by
    apply LinearMap.ext; intro v
    ext <;> simp [lin_spec,bas,oLin,vmap,G,B,Fin.sum_univ_four,zsmul_eq_mul] <;> ring
  exact congrArg LinearMap.range eq
private lemma minN (L : Submodule ℤ Q) (fg : L.FG) (non : L ≠ ⊥) :
    ∃ x ∈ L, 0<N x ∧ ∀ y ∈ L, 0<N y → N x≤N y := by
  obtain ⟨x,hx,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot non
  exact least L fg N (fun _ h => (nO h).imp fun n h => h.1)
    (fun d x => by simp [N,zsmul_eq_mul]; ring) ⟨x,hx,pos h⟩
private lemma normUnit (t : Bool) (u : Qˣ) (h : (rep t).map (left u.val) = rep t) :
    N (u : Q) = 1 := by
  have ne : rep t≠⊥ := by
    intro e; have H := basis_mem t 0; rw [e] at H; change bas t 0=0 at H
    cases t <;> norm_num [bas,QuaternionAlgebra.ext_iff] at H
  obtain ⟨x,hx,hp,min⟩ := minN (rep t) (by simp [rep]) ne
  have hu := min ((u:Q)*x)
    (h ▸ (show (left u.val) x ∈ (rep t).map (left u.val) from ⟨x,hx,rfl⟩))
    (by rw [nm]; exact mul_pos (pos u.ne_zero) hp)
  obtain ⟨w,hw,eq⟩ : x ∈ (rep t).map (left u.val) := h.symm ▸ hx
  change u.val*w=x at eq
  have we : 0<N w := by
    apply pos; intro he; rw [he,mul_zero] at eq; rw [←eq] at hp; norm_num [N] at hp
  rw [nm] at hu
  have hu' : N u.val*N x≤N x :=
    (mul_le_mul_of_nonneg_left (min _ hw we) (pos u.ne_zero).le).trans_eq
      ((nm ..).symm.trans (congrArg N eq))
  exact le_antisymm ((mul_le_mul_iff_left₀ hp).mp (hu'.trans_eq (one_mul _).symm))
    ((mul_le_mul_iff_left₀ hp).mp ((one_mul _).trans_le hu))


private def memTest (b : Bool) (x : Q) := ∀ i, integral (boc b x i)
private instance memDec (b : Bool) (x : Q) : Decidable (memTest b x) := by
  unfold memTest; infer_instance
private lemma backB (b : Bool) (v : V) (i : Fin 4) : boc b (lin (bas b) v) i=(v i:ℚ) := by
  cases b <;> fin_cases i <;> simp [boc,lin_spec,bas,Fin.sum_univ_four,zsmul_eq_mul] <;> ring
private lemma memB (b : Bool) (x : Q) : x ∈ rep b ↔ memTest b x := by
  constructor
  · rintro ⟨v,rfl⟩ i; rw [backB]; simp [integral]
  · intro H; use fun i => (boc b x i).num
    have he (i : Fin 4) : ((boc b x i).num:ℚ)=boc b x i := H i
    rw [lin_spec]; simp only [←Int.cast_smul_eq_zsmul ℚ,he]
    apply QuaternionAlgebra.ext <;> cases b <;> simp [Fin.sum_univ_four,boc,bas] <;> ring
private lemma mult_closed (t : Bool) : stable (rep t) := by
  rintro _ ⟨x,rfl⟩ _ hy; rw [←rep0] at hy; obtain ⟨y,rfl⟩ := hy
  rw [lin_spec,lin_spec,Finset.sum_mul]; apply Submodule.sum_mem; intro i _
  rw [smul_mul_assoc,Finset.mul_sum]; apply Submodule.smul_mem; apply Submodule.sum_mem; intro j _
  rw [mul_smul_comm]; apply Submodule.smul_mem; apply (memB ..).mpr
  exact (by decide +kernel : ∀ t i j, memTest t (bas t i*bas false j)) t i j
private def proj (t : Bool) := if t then (2:ℚ) else 1
private lemma integralRep (b : Bool) (x : Q) (hx : x ∈ rep b) : x ∈ order := by
  obtain ⟨v,rfl⟩ := hx; rw [lin_spec]; apply Submodule.sum_mem; intro i _; apply Submodule.smul_mem
  rw [←rep0,memB]; exact (by decide +kernel : ∀ b i, memTest false (bas b i)) b i
private def kerOK (t : Bool) (x : Q) := ∀ i, memTest t (x*bas t i)
private instance kerOKdec (b : Bool) (x : Q) : Decidable (kerOK b x) := by
  unfold kerOK; infer_instance
private lemma kmem (t : Bool) (x : Q) : (∀ y ∈ rep t, x*y ∈ rep t) ↔ kerOK t x := by
  constructor
  · intro h i; exact (memB ..).mp (h _ (basis_mem ..))
  · rintro h _ ⟨v,rfl⟩; rw [lin_spec,Finset.mul_sum]; apply Submodule.sum_mem; intro i _
    rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ((memB ..).mpr (h i))
local instance eqQ : DecidableEq Q := fun x y => decidable_of_iff
  (x.re=y.re ∧ x.imI=y.imI ∧ x.imJ=y.imJ ∧ x.imK=y.imK) QuaternionAlgebra.ext_iff.symm
private lemma permGen (t : Bool) (j : Fin (size t)) :
    ∃ u : Qˣ, u.val=elemU t j ∧ (rep t).map (left u.val)=rep t := by
  let g := elemU t j; let v := elemU t (-j)
  have checks : g*v=1 ∧ v*g=1 ∧ kerOK t g ∧ kerOK t v := by
    cases t <;> revert j <;> decide +kernel
  let u : Qˣ := ⟨g,v,checks.1,checks.2.1⟩; use u,rfl
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩; exact (kmem ..).mpr checks.2.2.1 _ hx
  · intro x hx
    exact ⟨v*x,(kmem ..).mpr checks.2.2.2 _ hx,by
      change g*(v*x)=x; rw [←mul_assoc,checks.1,one_mul]⟩
private def boxed (a b : Fin 7) (c d : Fin 3) : V := ![(a:ℤ)-3,(b:ℤ)-3,(c:ℤ)-1,(d:ℤ)-1]
private lemma allUnits (t : Bool) (u : Qˣ) (h : (rep t).map (left u.val) = rep t) :
    ∃ j, u.val=elemU t j := by
  have norm := normUnit t u h
  have kn := (kmem t u.val).mp
    (fun y hy => h ▸ (show left u.val y ∈ (rep t).map (left u.val) from ⟨y,hy,rfl⟩))
  let s := proj t; have spos : s≠0 := by cases t <;> decide +kernel
  have v0 : bas t 0=(s:ℚ) • (1:Q) := by cases t <;> decide +kernel
  have H := (kmem ..).mpr kn (bas t 0) (basis_mem ..); rw [v0,mul_smul_comm,mul_one] at H
  obtain ⟨z,hz⟩ := integralRep t _ H; change vmap z=s • (u:Q) at hz
  have eu : u.val=s⁻¹ • vmap z := by rw [hz,smul_smul,inv_mul_cancel₀ spos,one_smul]
  have ev : N (vmap z)≤4 := by
    rw [hz]; change N (proj t • u.val)≤4
    cases t <;> simp [proj,N,QuaternionAlgebra.re_smul] at norm ⊢ <;> linarith
  have e : 4*N (vmap z)=(2*(z 0:ℚ)+z 2)^2+(2*(z 1:ℚ)+z 3)^2+11*((z 2:ℚ)^2+(z 3:ℚ)^2) := by
    simp [N,vmap,G,B]; ring
  have enc {a : ℤ} (k : ℕ) (m : ℤ) (hm : (k:ℤ)=2*m+1) (ha : -m≤a ∧ a≤m) :
      ∃ x : Fin k, a=(x.val:ℤ)-m := ⟨⟨(a+m).toNat,by omega⟩,by change a=((a+m).toNat:ℤ)-m; omega⟩
  have bound (a b c d : ℤ) (h : a^2+b^2+11*(c^2+d^2)≤16) : -4≤a ∧ a≤4 ∧ -1≤c ∧ c≤1 := by
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have l := bound (2*z 0+z 2) (2*z 1+z 3) (z 2) (z 3) (by
    exact_mod_cast (show (2*(z 0:ℚ)+z 2)^2+(2*(z 1:ℚ)+z 3)^2+
      11*((z 2:ℚ)^2+(z 3:ℚ)^2)≤16 by linarith))
  have l' := bound (2*z 1+z 3) (2*z 0+z 2) (z 3) (z 2) (by
    exact_mod_cast (show (2*(z 1:ℚ)+z 3)^2+(2*(z 0:ℚ)+z 2)^2+
      11*((z 3:ℚ)^2+(z 2:ℚ)^2)≤16 by linarith))
  obtain ⟨a,ha⟩ := enc (a:=z 0) 7 3 rfl (by omega); obtain ⟨b,hb⟩ := enc (a:=z 1) 7 3 rfl (by omega)
  obtain ⟨c,hc⟩ := enc (a:=z 2) 3 1 rfl (by omega); obtain ⟨d,hd⟩ := enc (a:=z 3) 3 1 rfl (by omega)
  have ez : z=boxed a b c d := by funext i; fin_cases i <;> assumption
  have tab (t : Bool) : ∀ a b c d, let y := (proj t)⁻¹ • vmap (boxed a b c d)
      N y=1 → kerOK t y → ∃ j, y=elemU t j := by cases t <;> decide +kernel
  rw [ez] at eu; rw [eu] at norm kn ⊢; exact tab t _ _ _ _ norm kn
private noncomputable def stEquiv (t : Bool) : Fin (size t) ≃ stab t := by
  choose f hf hm using permGen t
  apply Equiv.ofBijective (fun j => (⟨f j,hm j⟩ : stab t)); constructor
  · intro a b h; have H := congrArg (fun x : stab t => x.val.val) h
    change (f a).val=(f b).val at H; rw [hf,hf] at H
    exact (by cases t <;> decide +kernel : Function.Injective (elemU t)) H
  · intro u; obtain ⟨j,h⟩ := allUnits t u.val u.property
    exact ⟨j,Subtype.ext (Units.ext ((hf j).trans h.symm))⟩


private def conn : Q := 1+iQ*B
private def coef (x : Q) : V := fun i => (boc true x i).num
private lemma ofIdeal (x : Q) : x ∈ rep true ↔ ∃ a ∈ order, ∃ b ∈ order, x=(2:ℤ) • a+conn*b := by
  constructor
  · rintro ⟨v,rfl⟩
    let A : Fin 4 → V := ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
    let C : Fin 4 → V := ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]
    have E (i : Fin 4) : bas true i=(2:ℤ) • oLin (A i)+conn*oLin (C i) := by
      fin_cases i <;> decide +kernel
    use ∑ i, v i • oLin (A i),order.sum_mem (fun i _ => order.smul_mem _ (om _)),
      ∑ i, v i • oLin (C i),order.sum_mem (fun i _ => order.smul_mem _ (om _))
    simp only [lin_spec,Finset.smul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; rw [E,smul_add,smul_comm (v i) (2:ℤ),mul_smul_comm]
  · rintro ⟨a,ha,b,hb,rfl⟩
    have h2 := mult_closed true (bas true 0) (basis_mem ..) a ha
    have c := (memB true conn).mpr (by decide +kernel)
    have eq : (2:ℤ) • a=bas true 0*a := by ext <;> simp [bas,zsmul_eq_mul]
    exact (rep true).add_mem (eq.symm ▸ h2) (mult_closed true _ c _ hb)
private def equivalent (L K : Submodule ℤ Q) := ∃ u : Qˣ, L=K.map (left u.val)
private noncomputable def conjug (a : Qˣ) (L K : Submodule ℤ Q) (eq : L = K.map (left a.val)) :
    {u : Qˣ // L.map (left u.val)=L} ≃ {v : Qˣ // K.map (left v.val)=K} := by
  have mem (x : Q) : a.val*x ∈ L ↔ x ∈ K := by
    rw [eq]; exact ⟨fun ⟨y,hy,h⟩ => a.isUnit.mul_right_inj.mp h ▸ hy,fun h => ⟨x,h,rfl⟩⟩
  have test (M : Submodule ℤ Q) (u : Qˣ) : M.map (left u.val)=M ↔ ∀ x, u.val*x ∈ M ↔ x ∈ M := by
    constructor
    · intro e x; rw [←e]; constructor
      · rintro ⟨y,hy,h⟩; rw [e]; exact u.isUnit.mul_right_inj.mp h ▸ hy
      · rw [e]; intro h; exact e ▸ (show left u.val x ∈ M.map (left u.val) from ⟨x,h,rfl⟩)
    · intro h; ext x; constructor
      · rintro ⟨y,hy,rfl⟩; exact (h y).mpr hy
      · intro hx; exact ⟨(↑u⁻¹:Q)*x,(h _).mp (by simpa using hx),by
          change u.val*((↑u⁻¹:Q)*x)=x; simp⟩
  refine {
    toFun := fun u => ⟨a⁻¹*u.val*a,(test ..).mpr ?_⟩
    invFun := fun v => ⟨a*v.val*a⁻¹,(test ..).mpr ?_⟩
    left_inv := fun _ => Subtype.ext (by simp [mul_assoc]),
    right_inv := fun _ => Subtype.ext (by simp [mul_assoc])}
  · intro x; rw [←mem,←mem x]; simpa [mul_assoc] using (test ..).mp u.property (a.val*x)
  · intro x; have e := mem ((↑a⁻¹:Q)*x); simp only [Units.mul_inv_cancel_left] at e
    rw [e]; simpa [mul_assoc] using (mem ((v.val:Q)*((↑a⁻¹:Q)*x))).trans ((test ..).mp v.property _)
private lemma distinct (a b : Bool) (h : equivalent (rep a) (rep b)) : a=b := by
  obtain ⟨u,h⟩ := h
  have E := (stEquiv a).trans ((conjug u _ _ h).trans (stEquiv b).symm)
  have eq := Fintype.card_congr E; cases a <;> cases b <;> first | rfl | norm_num [size] at eq
private lemma exclusive (L : Submodule ℤ Q) {a b : Bool} (hA : equivalent L (rep a))
    (hB : equivalent L (rep b)) : a=b := by
  obtain ⟨u,e₁⟩ := hA; obtain ⟨v,e₂⟩ := hB
  have E := (stEquiv a).trans ((conjug u _ _ e₁).symm.trans
    ((conjug v _ _ e₂).trans (stEquiv b).symm))
  have eq := Fintype.card_congr E; cases a <;> cases b <;> first | rfl | norm_num [size] at eq

end ElevenClassMass

open ElevenClassMass in
/-- **The two ideal classes and their masses at discriminant eleven.**
Let i and j anticommute and square to −1 and −11 over the rationals, and put β=(1+j)/2.
The order generated by i and β is maximal. Its principal right ideal and the right ideal
generated by 2 and 1+iβ represent precisely two classes: every nonzero finitely generated
integer lattice stable under right multiplication by the order is a left translate of exactly
one representative by an invertible quaternion. The units of their left orders are the powers
of i and of 1/2−i(1+j)/4, of orders four and six respectively. The full-unit mass is 5/12;
with units modulo the two central signs, the mass is 5/6.

Source: John Voight, *Quaternion Algebras*, [Example 42.3.11, p. 779](https://jvoight.github.io/quat-book.pdf#page=799)
and Theorem 25.1.1, p. 403. The classification here uses reduction in the two Gaussian planes. -/
public theorem the_two_ideal_classes_and_their_masses_at_discriminant_eleven :
    let V := ℍ[ℚ,(-1:ℚ),(-11:ℚ)]
    let tr (u : Vˣ) (L : Submodule ℤ V) := L.map (left u.val)
    let S (t : Bool) := {u : Vˣ // tr u (rep t)=rep t}
    IsMaximalOrder order ∧ rep false=order ∧
    (∀ x, x ∈ rep true ↔ ∃ a ∈ order, ∃ b ∈ order, x=(2:ℤ) • a+(1+(⟨0,1,0,0⟩:V)*⟨1/2,0,1/2,0⟩)*b) ∧
    (∀ t, (rep t).FG ∧ rep t≠⊥ ∧ ∀ x ∈ rep t, ∀ y ∈ order, x*y ∈ rep t) ∧
    (∀ L : Submodule ℤ V, L≠⊥ → L.FG → (∀ x ∈ L, ∀ y ∈ order, x*y ∈ L) →
      ∃! t, ∃ u : Vˣ, L=tr u (rep t)) ∧
    (∀ t (u : Vˣ), tr u (rep t)=rep t ↔ ∃ j : Fin (if t then 6 else 4),
      u.val=(if t then (⟨1/2,-1/4,0,-1/4⟩:V) else ⟨0,1,0,0⟩)^j.val) ∧
    Nat.card (S false)=4 ∧ Nat.card (S true)=6 ∧
    (Nat.card (S false):ℚ)⁻¹+(Nat.card (S true):ℚ)⁻¹=5/12 ∧
    2/(Nat.card (S false):ℚ)+2/(Nat.card (S true):ℚ)=5/6 := by
  have card (t : Bool) : Nat.card (stab t)=size t := by
    rw [←Nat.card_congr (stEquiv t),Nat.card_fin]
  refine ⟨maximal,rep0,ofIdeal,?_,?_,?_,card false,card true,?_,?_⟩
  · intro t; refine ⟨by simp [rep],?_,mult_closed t⟩; intro e
    have h := basis_mem t 0; rw [e] at h; change bas t 0=0 at h
    cases t <;> norm_num [bas,QuaternionAlgebra.ext_iff] at h
  · intro L hn fg st; obtain ⟨t,u,h⟩ := classify L hn fg st
    exact ⟨t,⟨u,h⟩,fun b hb => exclusive L hb ⟨u,h⟩⟩
  · intro t u; constructor
    · exact allUnits t u
    · rintro ⟨j,h⟩; obtain ⟨v,hv,he⟩ := permGen t j
      exact (Units.ext (h.trans hv.symm) : u=v).symm ▸ he
  · change (Nat.card (stab false):ℚ)⁻¹+(Nat.card (stab true):ℚ)⁻¹=5/12
    rw [card,card]; norm_num [size]
  · change 2/(Nat.card (stab false):ℚ)+2/(Nat.card (stab true):ℚ)=5/6
    rw [card,card]; norm_num [size]

end MetaMathlibExt
