/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.DualNumber
import Mathlib.Tactic

namespace MetaMathlibExt
namespace InfinitesimalImage
public local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev F := ZMod 3
private abbrev Mat := Matrix (Fin 2) (Fin 2) F
private abbrev Q := (F × F) × F × F
private def raw (a b c d : F) : Q := ((a,b),c,d)
private def m (x : Q) : Mat := !![x.1.1,x.1.2; x.2.1,x.2.2]
private def q (x : Mat) := raw (x 0 0) (x 0 1) (x 1 0) (x 1 1)
private lemma mq (x : Mat) : m (q x)=x := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private def d (x : Q) := x.1.1*x.2.2-x.1.2*x.2.1
private def tr (x : Q) := x.1.1+x.2.2
private def one := raw 1 0 0 1
private def mult (x y : Q) := raw (x.1.1*y.1.1+x.1.2*y.2.1) (x.1.1*y.1.2+x.1.2*y.2.2)
  (x.2.1*y.1.1+x.2.2*y.2.1) (x.2.1*y.1.2+x.2.2*y.2.2)
private lemma mm (x y : Q) : m (mult x y)=m x*m y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m,mult,raw,Matrix.mul_apply,Fin.sum_univ_two]
private lemma idM : m one=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma detM (x : Q) : (m x).det=d x := Matrix.det_fin_two _
private def C := raw 0 (-2) 1 1
private def U (a : F) := raw 1 a 0 1
private def P (g t : Q) :=
  let x := if t.1.1=1 ∧ t.2.1=0 then t.1.2 else t.1.1-1
  let y := if t.1.1=1 ∧ t.2.1=0 then t.2.2-1 else t.2.1
  raw x (g.1.1*x+g.1.2*y) y (g.2.1*x+g.2.2*y)
private def good (g t : Q) := tr g=1 ∧ d g=2 ∧ tr t=2 ∧ d t=1 ∧ t≠one
private instance decGood (g t : Q) : Decidable (good g t) := by unfold good; infer_instance
private def check (a : F) := ∀ b c e : F, let g := raw a b c e
    tr g=1 → d g=2 → ∀ t : Q, good g t → d (P g t)≠0 ∧ mult g (P g t)=mult (P g t) C ∧
      ∃ k : F,k≠0 ∧ mult t (P g t)=mult (P g t) (U k)
private lemma check0 : check 0 := by unfold check; decide +kernel
private lemma check1 : check 1 := by unfold check; decide +kernel
private lemma check2 : check 2 := by unfold check; decide +kernel
private lemma canonical (g t : Q) (h : good g t) : d (P g t)≠0 ∧
    mult g (P g t)=mult (P g t) C ∧ ∃ k : F,k≠0 ∧ mult t (P g t)=mult (P g t) (U k) := by
  obtain ⟨⟨a,b⟩,c,e⟩ := g; have ca : check a := by
    fin_cases a <;> first | exact check0 | exact check1 | exact check2
  exact ca b c e h.1 h.2.1 t h
private def word (a b : Q) : List Bool → Q
  | [] => one
  | h::l => mult (if h then b else a) (word a b l)
private def decode : ℕ → List Bool
  | 0 | 1 => []
  | n+2 => (decide ((n+2)%2=1))::decode ((n+2)/2)
private def words : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,14,
  29,59,51,12,25,0,0,0,21,10,43,17,8,
  35,0,1,20,0,3,41,0,7,52,0,28,11,
  2,0,57,36,5,0,0,58,42,40,56,0,66,
  0,64,0,50,16,0,37,67,0,18,33,0,13,
  9,6,4,0,19,0,27,0,24,34,53,0,65,
  32,26,0]
private def certificate (x : Q) := decode (words[x.1.1.val+3*x.1.2.val+9*x.2.1.val+27*x.2.2.val]!)
private lemma basisWords : ∀ x : Q, d x≠0 → word C (U 1) (certificate x)=x := by decide +kernel
private lemma gen (H : Submonoid Mat) (c : m C ∈ H) (u : m (U 1) ∈ H)
    (x : Mat) (h : x.det ≠ 0) : x ∈ H := by
  have mem (l) : m (word C (U 1) l)∈H := by
    induction l with
    | nil => exact idM ▸ H.one_mem
    | cons a l ih => cases a <;> rw [word,mm] <;> exact H.mul_mem (by assumption) ih
  have hx : d (q x)≠0 := by rw [←detM,mq]; exact h
  simpa only [basisWords _ hx,mq] using mem (certificate (q x))
private lemma transPower (k : F) (hk : k ≠ 0) : ∃ n : Fin 3,  (m (U k)) ^ n.val = m (U 1) := by
  have E (x y : F) : m (U x)*m (U y)=m (U (x+y)) := by rw [←mm]; congr 1; simp [U,raw,mult,add_comm]
  have powU (n : ℕ) : (m (U k))^n=m (U (n*k)) := by
    induction n with
    | zero => norm_num; exact idM.symm
    | succ n h => rw [pow_succ,h,E,Nat.cast_succ,add_mul,one_mul]
  obtain ⟨n,h⟩ := (by decide +kernel : ∀ k : F,k≠0 → ∃ n : Fin 3,(n.val:F)*k=1) k hk
  exact ⟨n,by rw [powU,h]⟩
private lemma generates (H : Submonoid Mat) (g t : Mat) (hg : g ∈ H) (ht : t ∈ H)
    (traceG : g.trace = 1) (detG : g.det = 2) (traceT : t.trace = 2) (detT : t.det = 1)
    (nt : t ≠ 1) :
    ∀ x : Mat, x.det≠0 → x∈H := by
  have gg : good (q g) (q t) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [Matrix.trace_fin_two,tr,q,raw] using traceG
    · simpa only [Matrix.det_fin_two,d,q,raw] using detG
    · simpa only [Matrix.trace_fin_two,tr,q,raw] using traceT
    · simpa only [Matrix.det_fin_two,d,q,raw] using detT
    · intro he; apply nt; rw [←mq t,he,idM]
  obtain ⟨hp,hgP,k,hk,htP⟩ := canonical _ _ gg
  let p := m (P (q g) (q t))
  have hpd : p.det≠0 := by rw [detM]; exact hp
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero p hpd
  let i : Mat := ↑G⁻¹
  have pi' : p*i=1 := G.mul_inv; have ip : i*p=1 := G.inv_mul
  let f : Mat →* Mat := {
    toFun := fun x => p*x*i
    map_one' := by simpa using pi'
    map_mul' := fun x y => by simp only [mul_assoc,←mul_assoc i p,ip,one_mul] }
  have conj (x y : Mat) (h : x*p=p*y) : f y=x := by
    change p*y*i=x; rw [←h,mul_assoc,pi',mul_one]
  have c : m C∈H.comap f := by
    change f (m C)∈H; rw [conj g _ (by simpa only [mm,mq,p] using congrArg m hgP)]; exact hg
  have u : m (U k)∈H.comap f := by
    change f (m (U k))∈H; rw [conj t _ (by simpa only [mm,mq,p] using congrArg m htP)]; exact ht
  obtain ⟨n,hn⟩ := transPower k hk
  have all := gen (H.comap f) c (hn ▸ (H.comap f).pow_mem u n.val)
  intro x hx; have hi : i.det≠0 := (G⁻¹).det_ne_zero
  have mem := all (i*x*p) (by
    rw [Matrix.det_mul,Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hi hx) hpd)
  change p*(i*x*p)*i∈H at mem
  simpa only [←mul_assoc,pi',one_mul,mul_assoc x p i,mul_one] using mem


private abbrev D := DualNumber F
private abbrev A := Matrix (Fin 2) (Fin 2) D
private abbrev B := DualNumber Mat
private abbrev split : A ≃ₐ[F] B := Matrix.dualNumberEquiv
private def pair (x y : Mat) : B := ⟨x,y⟩
private lemma pm (x y z w : Mat) : pair x y*pair z w=pair (x*z) (x*w+y*z) := by
  apply TrivSqZeroExt.ext rfl; change x*w+y*z=x*w+y*z; rfl
private lemma ps (u : B) : pair u.fst u.snd=u := rfl
private def addQ (a b : Q) := raw (a.1.1+b.1.1) (a.1.2+b.1.2) (a.2.1+b.2.1) (a.2.2+b.2.2)
private def sc (k : F) (a : Q) := raw (k*a.1.1) (k*a.1.2) (k*a.2.1) (k*a.2.2)
private def dd (a b : Q) := a.1.1*b.2.2+b.1.1*a.2.2-a.1.2*b.2.1-b.1.2*a.2.1
private lemma plus (a b : Q) : m (addQ a b)=m a+m b := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma scal (k : F) (a : Q) : m (sc k a)=k • m a := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
private def dbl (a b : Q) := addQ (mult a b) (mult b a)
private lemma fourth (a b : Q) (ha : tr a = 0 ∧ d a = 1) (hb : tr b = 1 ∧ dd a b = 0) :
    (pair (m a) (m b))^4=pair 1 (m a) := by
  have cert : ∀ a b : Q,tr a=0 ∧ d a=1 → tr b=1 ∧ dd a b=0 →
      mult (mult a a) (mult a a)=one ∧ dbl (mult a a) (dbl a b)=a := by decide +kernel
  obtain ⟨h1,h2⟩ := cert _ _ ha hb
  rw [show 4=2*2 by decide,pow_mul,sq,sq,pm,pm]; congr 1
  · simpa only [mm,idM] using congrArg m h1
  · simpa only [dbl,plus,mm] using congrArg m h2
private lemma determinant (a b : Q) : (split.symm (pair (m a) (m b))).det = (⟨d a,dd a b⟩ : D) := by
  rw [Matrix.det_fin_two]; apply TrivSqZeroExt.ext
  · rfl
  · change a.1.1*b.2.2+b.1.1*a.2.2-(a.1.2*b.2.1+b.1.2*a.2.1)=dd a b; unfold dd; ring
private lemma trace' (a b : Q) : (split.symm (pair (m a) (m b))).trace=(⟨tr a,tr b⟩ : D) := by
  rw [Matrix.trace_fin_two]; rfl
private def conjQ (i : F) (a : Q) := mult (mult (U i) a) (U (-i))
private lemma span (a x : Q) (ha : tr a = 0 ∧ d a = 1) (hx : tr x = 0) :
    ∃ i : F × F × F,x=addQ (addQ (sc i.1 a) (sc i.2.1 (conjQ 1 a))) (sc i.2.2 (conjQ (-1) a)) :=
  (by decide +kernel : ∀ a x : Q,tr a=0 ∧ d a=1 → tr x=0 →
    ∃ i : F × F × F,x=addQ (addQ (sc i.1 a) (sc i.2.1 (conjQ 1 a)))
      (sc i.2.2 (conjQ (-1) a))) _ _ ha hx
private abbrev reduce : B →* Mat := ⟨⟨TrivSqZeroExt.fst,rfl⟩,fun _ _ => rfl⟩
/-- The image after taking the constant term of every matrix entry. -/
public def residualMatrix (x : Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 3))) :=
  Matrix.of fun i j => (x i j).fst
private abbrev cardTest := {z : Q × Q // d z.1≠0 ∧ dd z.1 z.2=0}
private noncomputable def equivCard : cardTest ≃ {x : A // x.det.fst≠0 ∧ x.det.snd=0} where
  toFun z := ⟨split.symm (pair (m z.val.1) (m z.val.2)), by rw [determinant]; exact z.prop⟩
  invFun x := ⟨(q (split x).fst,q (split x).snd),by
    have e := determinant (q (split x).fst) (q (split x).snd)
    rw [mq,mq,ps,split.symm_apply_apply] at e
    simpa only [e,TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk] using x.prop⟩
  left_inv z := rfl
  right_inv z := by
    apply Subtype.ext; change split.symm (pair _ _)=_; rw [mq,mq,ps,split.symm_apply_apply]
private lemma size : Nat.card {x : A // x.det.fst≠0 ∧ x.det.snd=0}=1296 := by
  rw [Nat.card_congr equivCard.symm,Nat.card_eq_fintype_card]; decide +kernel

private lemma move (s r x z : Mat) (h : r * s = 1) :
    pair s z*pair 1 x=pair 1 (s*x*r)*pair s z := by
  rw [pm,pm]; simp only [one_mul,mul_one,mul_assoc (s*x) r s,h]; rw [add_comm]
private lemma kernelTrace (x : Mat) : (split.symm (pair 1 x)).det=⟨1,x.trace⟩ := by
  have h := determinant (q 1) (q x); rw [mq,mq] at h
  rw [h]; apply TrivSqZeroExt.ext
  · change d (q 1)=1; decide +kernel
  · change dd (q 1) (q x)=x.trace; simp [dd,q,raw,Matrix.trace_fin_two,add_comm]
private lemma kernelSize : Nat.card {x : Mat // x.trace=0}=27 := by
  let e : {x : Q // tr x=0} ≃ {x : Mat // x.trace=0} := {
    toFun := fun a => ⟨m a.val,by rw [Matrix.trace_fin_two]; exact a.prop⟩
    invFun := fun a => ⟨q a.val,by simpa only [tr,q,raw,Matrix.trace_fin_two] using a.prop⟩
    left_inv := fun _ => rfl
    right_inv := fun a => Subtype.ext (mq a.val) }
  rw [Nat.card_congr e.symm,Nat.card_eq_fintype_card]; decide +kernel
private lemma large {G : Type*} [Group G] (ρ : G →* Aˣ) (f t w : G)
    (detAll : ∀ g, (ρ g).val.det.snd = 0)
    (f2 : (residualMatrix (ρ f)).trace = 1 ∧ (residualMatrix (ρ f)).det = 2)
    (inertia : (residualMatrix (ρ t)).trace = 2 ∧ (residualMatrix (ρ t)).det = 1 ∧
      residualMatrix (ρ t) ≠ 1)
    (f7 : (ρ w).val.trace = ⟨0, 1⟩ ∧ (ρ w).val.det = 1) :
    Set.range (fun g => (ρ g).val)={x : A | x.det.fst≠0 ∧ x.det.snd=0} := by
  let η := split.toAlgHom.toMonoidHom.comp ((Units.coeHom A).comp ρ); let η₀ := reduce.comp η
  have onto (v : Mat) (h : v.det≠0) : ∃ g,η₀ g=v :=
    generates (MonoidHom.mrange η₀) _ _ ⟨f,rfl⟩ ⟨t,rfl⟩ f2.1 f2.2
      inertia.1 inertia.2.1 inertia.2.2 _ h
  let K (x : Mat) := ∃ g,η g=pair 1 x
  have add {x y} (h : K x) (k : K y) : K (x+y) := by
    obtain ⟨g,h⟩ := h; obtain ⟨f,k⟩ := k; refine ⟨g*f,?_⟩; rw [map_mul,h,k,pm]; simp [add_comm]
  have times (x : Mat) (c : F) (h : K x) : K (c • x) := by
    have h0 : K 0 := ⟨1,η.map_one⟩
    fin_cases c
    · change K ((0:F) • x); simpa only [zero_smul] using h0
    · change K ((1:F) • x); simpa only [one_smul] using h
    · change K ((2:F) • x); rw [show (2:F)=1+1 by decide,add_smul,one_smul]; exact add h h
  let a := q (η w).fst; let b := q (η w).snd
  have unpack (g : G) : split.symm (pair (m (q (η g).fst)) (m (q (η g).snd)))=(ρ g).val := by
    rw [mq,mq,ps]; exact split.symm_apply_apply _
  have h1 : tr a=0 ∧ tr b=1 := by
    have h := trace' a b; rw [unpack,f7.1] at h
    exact ⟨(congrArg TrivSqZeroExt.fst h).symm,(congrArg TrivSqZeroExt.snd h).symm⟩
  have h2 : d a=1 ∧ dd a b=0 := by
    have h := determinant a b; rw [unpack,f7.2] at h
    exact ⟨(congrArg TrivSqZeroExt.fst h).symm,(congrArg TrivSqZeroExt.snd h).symm⟩
  have ha : tr a=0 ∧ d a=1 := ⟨h1.1,h2.1⟩
  have ka : K (m a) := by
    refine ⟨w^4,?_⟩; rw [map_pow]; have H := fourth a b ha ⟨h1.2,h2.2⟩
    rwa [show pair (m a) (m b)=η w by dsimp [a,b]; rw [mq,mq,ps]] at H
  have conjugate (j : F) : K (m (conjQ j a)) := by
    obtain ⟨g,hg⟩ := onto (m (U j)) (by rw [detM]; simp [d,U,raw])
    obtain ⟨v,hv⟩ := ka
    let s := m (U j); let r := m (U (-j)); let x := m a
    have rs : r*s=1 := by rw [←idM,←mm]; congr 1; simp [U,raw,mult,one]
    have eq : η g*pair 1 x=pair 1 (s*x*r)*η g := by
      have eg : η g=pair s (η g).snd := by change (η g).fst=s at hg; rw [←hg,ps]
      calc
        _ = pair s (η g).snd*pair 1 x := congrArg (·*pair 1 x) eg
        _ = _ := (move s r x _ rs).trans (congrArg (pair 1 (s*x*r)*·) eg.symm)
    refine ⟨g*v*g⁻¹,?_⟩; change η _=pair 1 (m (mult (mult _ _) _))
    rw [mm,mm,map_mul,map_mul,hv,eq,mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]
  have kernel (x : Mat) (h : x.trace=0) : K x := by
    obtain ⟨⟨i,j,k⟩,e⟩ := span a (q x) ha (by simpa only [tr,q,raw,Matrix.trace_fin_two] using h)
    have eq := congrArg m e; rw [mq,plus,plus,scal,scal,scal] at eq; rw [eq]
    exact add (add (times _ _ ka) (times _ _ (conjugate 1))) (times _ _ (conjugate (-1)))
  ext x; constructor
  · rintro ⟨g,rfl⟩; refine ⟨?_,detAll g⟩
    exact ((Matrix.GeneralLinearGroup.det (ρ g)).isUnit.map
      (TrivSqZeroExt.fstHom F F F).toRingHom).ne_zero
  · intro h; change x.det.fst≠0 ∧ x.det.snd=0 at h
    let v := (split x).fst
    have z (y : A) : split.symm (pair (m (q (split y).fst)) (m (q (split y).snd)))=y := by
      rw [mq,mq,ps,split.symm_apply_apply]
    have dets (y : A) : y.det.fst=(split y).fst.det := by
      have e := congrArg TrivSqZeroExt.fst (determinant (q (split y).fst) (q (split y).snd))
      rw [z] at e; rw [←mq (split y).fst,detM]; exact e
    obtain ⟨g,hg⟩ := onto v ((dets x) ▸ h.1)
    let y : A := (ρ g⁻¹).val*x
    have base : (split y).fst=1 := by
      change reduce (split (_*x))=1; rw [map_mul,map_mul]; change η₀ g⁻¹ * v=1
      rw [←hg,←map_mul,inv_mul_cancel,map_one]
    have con : y.det.snd=0 := by
      change ((_ : A)*x).det.snd=0; rw [Matrix.det_mul,DualNumber.snd_mul,detAll,h.2]; simp
    have trY : (split y).snd.trace=0 := by
      have e := congrArg TrivSqZeroExt.snd (determinant (q (split y).fst) (q (split y).snd))
      rw [z,base] at e; change y.det.snd=dd (q 1) (q (split y).snd) at e
      rw [con] at e; simpa [dd,q,raw,Matrix.trace_fin_two,add_comm] using e.symm
    obtain ⟨r,hr⟩ := kernel _ trY
    have hy : (ρ r).val=y := by
      apply split.injective; change η r=split y; rw [hr,←base,ps]
    refine ⟨g*r,?_⟩; change (ρ (g*r)).val=x
    rw [map_mul,Units.val_mul,hy]; change (ρ g).val*((ρ g⁻¹).val*x)=x
    rw [←mul_assoc,←Units.val_mul,←map_mul,mul_inv_cancel,map_one,Units.val_one,one_mul]
end InfinitesimalImage
open InfinitesimalImage
attribute [local instance] InfinitesimalImage.primeThree

/-- **The full determinant-constrained infinitesimal image at level fifty-seven.**
For the minimal representation of 57B modulo three put D=𝔽₃[ε]/(ε²). Assume its lift to D
from the local Hecke order, with constant cyclotomic determinant and nontrivial unipotent
residual inertia at 19. Assume the Frobenius trace and determinant pairs at 2 modulo ε and
at 7 over D are (1,2) and (ε,1), respectively. The residual image is GL₂(𝔽₃); the full
image is {M∈GL₂(D) : det M∈𝔽₃ˣ}, of order 1296. Above the identity the kernel consists
of the 27 matrices I+εX with tr X=0. Indeed at 7, M⁴=I+εM̄. Conjugation by residual
matrices generates every trace-zero direction from M̄. In particular the residual image
alone would not suffice to determine the image over D.

Source: H. Darmon, F. Diamond and R. Taylor, *Fermat’s Last Theorem*,
[Example 3.28 and Exercise 3.30, pp. 95–96](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=95).
The image over the dual numbers is the answer to the exercise. -/
public theorem the_full_determinant_constrained_infinitesimal_image_at_level_fifty_seven :
    let V := Matrix (Fin 2) (Fin 2) (DualNumber (ZMod 3))
    Nat.card {x : V // x.det.fst≠0 ∧ x.det.snd=0}=1296 ∧
    Nat.card {x : Matrix (Fin 2) (Fin 2) (ZMod 3) // x.trace=0}=27 ∧
    (∀ x : Matrix (Fin 2) (Fin 2) (ZMod 3),
      (Matrix.dualNumberEquiv.symm (⟨1,x⟩ : DualNumber _)).det=⟨1,x.trace⟩) ∧
    ∀ (G : Type) [Group G] (ρ : G →* Vˣ) (f t w : G), (∀ g,(ρ g).val.det.snd=0) →
      (residualMatrix (ρ f)).trace=1 ∧ (residualMatrix (ρ f)).det=2 →
      (residualMatrix (ρ t)).trace=2 ∧ (residualMatrix (ρ t)).det=1 ∧ residualMatrix (ρ t)≠1 →
      (ρ w).val.trace=⟨0,1⟩ ∧ (ρ w).val.det=1 →
      Set.range (fun g => (ρ g).val)={x : V | x.det.fst≠0 ∧ x.det.snd=0} :=
  ⟨size,kernelSize,kernelTrace,fun _ _ => large⟩

end MetaMathlibExt
