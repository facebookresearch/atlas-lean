/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Integral
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! # The local cubic power order at three for the cube root of 28 -/

namespace MetaMathlibExt
open Polynomial PadicInt QuadraticAlgebra
private abbrev Z := ℤ_[3]
private abbrev K := ℚ_[3]
private abbrev B (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) (-1)
private abbrev O (R : Type*) [CommRing R] := R × B R
private noncomputable abbrev pol (R : Type*) [CommRing R] : R[X] := X^3-28
private lemma cube : ∃ u : Zˣ, u.val^3=28 ∧ toZModPow 2 u.val=1 := by
  let f : ℤ[X] := 27*X^3+9*X^2+X-1
  have E (x : Z) : aeval x f=27*x^3+9*x^2+x-1 := by simp [f,map_ofNat]
  have D (x : Z) : aeval x f.derivative=81*x^2+18*x+1 := by simp [f,map_ofNat]; ring
  have small (x : Z) : ‖x‖<1 ↔ toZMod x=0 := by
    rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod]; rfl
  have H : ‖(36:Z)‖<1 := (small _).mpr (by rw [map_ofNat]; decide)
  have J : ‖(100:Z)‖=1 := norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 100)
  obtain ⟨b,h,_,_,_⟩ := hensels_lemma (F:=f) (a:=(1:Z)) (by
    rw [E,D]; norm_num at *; simpa only [J,one_pow] using H)
  let u := 1+9*b; have A : u^3=28 := by rw [E] at h; dsimp [u]; linear_combination 27*h
  have C : toZModPow 2 u=1 := by
    simp only [u,map_add,map_mul,map_one,map_ofNat,
      show (9:ZMod (3^2))=0 by decide,zero_mul,add_zero]
  have U : IsUnit u := PadicInt.isUnit_iff.mpr (le_antisymm (norm_le_one _) (le_of_not_gt fun e ↦ by
    have S := (small _).mp e
    simp only [u,map_add,map_mul,map_one,map_ofNat,
      show (9:ZMod 3)=0 by decide,zero_mul,add_zero] at S
    exact one_ne_zero S))
  exact ⟨U.unit,by rw [U.unit_spec]; exact A,by rw [U.unit_spec]; exact C⟩
private noncomputable def coeff {R : Type*} [CommRing R] : R →+* O R :=
  (RingHom.id R).prod (algebraMap R (B R))
private noncomputable def vec {R : Type*} [CommRing R] (a b c : R) : AdjoinRoot (pol R) :=
  let t := AdjoinRoot.root (pol R); let i := AdjoinRoot.of (pol R); i a+i b*t+i c*t^2
private lemma coord {R : Type*} [CommRing R] [Nontrivial R] (x : AdjoinRoot (pol R)) :
    ∃ a b c, x=vec a b c := by
  let h : (pol R).Monic := by dsimp [pol]; monicity!
  let e := (AdjoinRoot.powerBasis' h).basis.reindex
    (finCongr (show (pol R).natDegree=3 by dsimp [pol]; compute_degree!))
  have val (i : Fin 3) : e i=AdjoinRoot.root (pol R)^i.val := by
    rw [Module.Basis.reindex_apply,PowerBasis.basis_eq_pow]; rfl
  refine ⟨e.repr x 0,e.repr x 1,e.repr x 2,(e.sum_repr x).symm.trans ?_⟩
  rw [Fin.sum_univ_three]; simp [val,vec,Algebra.smul_def,AdjoinRoot.algebraMap_eq]
private noncomputable def eval {R : Type*} [CommRing R] (u : Rˣ) (H : u.val ^ 3 = 28) :
    AdjoinRoot (pol R) →+* O R :=
  AdjoinRoot.lift coeff (u.val,(⟨0,u.val⟩:B R)) (by
    simp only [pol,eval₂_sub,eval₂_X_pow,eval₂_ofNat]; apply Prod.ext
    · change u.val^3-28=0; rw [H,sub_self]
    · apply QuadraticAlgebra.ext <;>
      simp [pow_succ,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; linear_combination H)
private lemma vals {R : Type*} [CommRing R] (u : Rˣ) (H : u.val ^ 3 = 28) (a b c : R) :
    eval u H (vec a b c)=(a+b*u.val+c*u.val^2,(⟨a-c*u.val^2,b*u.val-c*u.val^2⟩:B R)) := by
  simp only [vec,map_add,map_mul,map_pow]
  have C (x : R) : eval u H (AdjoinRoot.of (pol R) x)=coeff x := AdjoinRoot.lift_of ..
  have X : eval u H (AdjoinRoot.root (pol R))=(u.val,(⟨0,u.val⟩:B R)) := AdjoinRoot.lift_root ..
  rw [C,C,C,X]; apply Prod.ext
  · rfl
  · apply QuadraticAlgebra.ext <;>
      simp [coeff,pow_two,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
private lemma range {R : Type*} [CommRing R] [Nontrivial R] (u : Rˣ) (H : u.val ^ 3 = 28)
    (x : O R) :
    x∈(eval u H).range ↔ (3:R)∣x.1-x.2.re-x.2.im := by
  constructor
  · rintro ⟨y,rfl⟩; obtain ⟨a,b,c,rfl⟩ := coord y; rw [vals]; exact ⟨c*u.val^2,by dsimp; ring⟩
  · rintro ⟨c,C⟩; refine ⟨vec (x.2.re+c) ((x.2.im+c)*u⁻¹.val) (c*u⁻¹.val^2),?_⟩
    rw [vals]; have I := u.inv_mul; have T : u⁻¹.val^2*u.val^2=1 := by rw [← mul_pow,I,one_pow]
    simp only [mul_assoc,I,T,mul_one]
    exact Prod.ext (by linear_combination -C)
      (QuadraticAlgebra.ext (by dsimp; ring) (by dsimp; ring))
private lemma inj {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (u : Rˣ) (H : u.val ^ 3 = 28) :
    Function.Injective (eval u H) := by
  intro x y E; obtain ⟨a,b,c,X⟩ := coord (x-y); have V := congrArg (eval u H) X
  rw [map_sub,E,sub_self,vals] at V
  have p := congrArg Prod.fst V; have q := congrArg (fun z : O R ↦ z.2.re) V
  have r := congrArg (fun z : O R ↦ z.2.im) V
  change 0=a+b*u.val+c*u.val^2 at p; change 0=a-c*u.val^2 at q; change 0=b*u.val-c*u.val^2 at r
  have C : (3:R)*(c*u.val^2)=0 := by linear_combination -p+q+r
  obtain rfl := (mul_eq_zero.mp ((mul_eq_zero.mp C).resolve_left (by norm_num))).resolve_right
    (pow_ne_zero _ u.ne_zero)
  have A : a=0 := by linear_combination -q
  obtain rfl := (mul_eq_zero.mp (show b*u.val=0 by linear_combination -r)).resolve_right u.ne_zero
  rw [A] at X; exact sub_eq_zero.mp (X.trans (by simp [vec]))
private lemma radDiv (z : B Z) : (1-(QuadraticAlgebra.omega:B Z))∣z ↔ (3:Z)∣z.re+z.im := by
  constructor
  · rintro ⟨v,rfl⟩; refine ⟨v.im,?_⟩
    simp [QuadraticAlgebra.omega,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]; ring
  · rintro ⟨d,D⟩; refine ⟨⟨z.re-d,d⟩,?_⟩; apply QuadraticAlgebra.ext <;>
      simp [QuadraticAlgebra.omega,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul];
      linear_combination D
private noncomputable def residue : O Z →+ ZMod 3 := {
  toFun := fun x ↦ toZMod (x.1-x.2.re-x.2.im)
  map_zero' := by simp
  map_add' := fun x y ↦ by simp; ring }
private lemma rz (x : Z) : toZMod x=0 ↔ (3:Z)∣x := by
  rw [← RingHom.mem_ker,ker_toZMod,maximalIdeal_eq_span_p,Ideal.mem_span_singleton]; rfl
private lemma whole (u : Zˣ) (H : u.val ^ 3 = 28) :
    (eval u H).range.toAddSubgroup.index=3 ∧ ∀ z : O Z,
      (∀ x : O Z,z*x∈(eval u H).range) ↔ (3:Z)∣z.1 ∧ (1-(QuadraticAlgebra.omega:B Z))∣z.2 := by
  have ker : (eval u H).range.toAddSubgroup=residue.ker := by
    ext x; exact (range ..).trans (rz _).symm
  have sur : Function.Surjective residue := fun y ↦ ⟨(y.val,0),by
    change toZMod (p:=3) ((y.val:Z)-0-0)=_; simp⟩
  refine ⟨?_,fun z ↦ ?_⟩
  · rw [ker,AddSubgroup.index_eq_card,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective residue sur).toEquiv,
      Nat.card_zmod]
  · rw [radDiv]; constructor
    · intro h; have p := (range ..).mp (h (1,0)); have q := (range ..).mp (h (0,1))
      constructor
      · simpa using p
      · apply dvd_neg.mp; simpa [sub_eq_add_neg,neg_add_rev,add_comm] using q
    · rintro ⟨⟨a,A⟩,⟨b,B⟩⟩ x; apply (range ..).mpr
      refine ⟨a*x.1-b*(x.2.re+x.2.im)+z.2.im*x.2.im,?_⟩
      change z.1*x.1-((z.2*x.2).re)-((z.2*x.2).im)=_
      rw [A,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
      linear_combination -(x.2.re+x.2.im)*B

private lemma pnorm : ‖(3:K)‖=1/3 := by simpa using Padic.norm_p (p:=3)
private lemma isField : IsField (B K) := by
  rw [QuadraticAlgebra.isField_iff_not_isSquare_discr]; rintro ⟨z,H⟩
  have V : z^2=(-3:K) := by rw [sq,← H]; norm_num [QuadraticAlgebra.discr_def]
  have T := congrArg Padic.valuation V
  have E : (-3:K).valuation=1 := by
    have U : (-3:K)=(-1)*3 := by ring
    rw [U,Padic.valuation_mul (by norm_num) (by norm_num),show (-1:K).valuation=0 by
      have j := Padic.valuation_pow (-1:K) 2; norm_num at j; omega]
    simp
  rw [Padic.valuation_pow,E] at T; omega
private lemma integral (z : B K) : IsIntegral Z z ↔ ‖z.re‖≤1 ∧ ‖z.im‖≤1 := by
  rw [QuadraticAlgebra.isIntegral_iff]; have coord (x : K) : x∈Set.range (algebraMap Z K) ↔ ‖x‖≤1 :=
    ⟨fun ⟨v,h⟩ ↦ h ▸ v.prop,fun H ↦ ⟨⟨x,H⟩,rfl⟩⟩
  rw [coord,coord]; constructor
  · rintro ⟨T,N⟩
    have two : ‖(2:K)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2)
    have four : ‖(4:K)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 4)
    have I : ‖(3:K)*z.im^2‖≤1 := by
      rw [show (3:K)*z.im^2=4*QuadraticAlgebra.norm z-(QuadraticAlgebra.trace z)^2 by
        rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.trace_def]; ring,sub_eq_add_neg]
      apply (Padic.nonarchimedean ..).trans; rw [norm_mul,four,one_mul,_root_.norm_neg,norm_pow]
      exact max_le N (pow_le_one₀ (norm_nonneg _) T)
    rw [norm_mul,pnorm,norm_pow] at I
    have im : ‖z.im‖≤1 := by
      by_contra! h; have nz : z.im≠0 := fun H ↦ by rw [H,_root_.norm_zero] at h; linarith
      rw [Padic.norm_eq_zpow_neg_valuation nz] at h I
      have ord : 0 < -z.im.valuation := (one_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<3)).mp h
      have large := zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤3)
        (show (1:ℤ)≤ -z.im.valuation by omega)
      rw [zpow_one] at large; change (1/3:ℝ)*((3:ℝ)^(-z.im.valuation))^2≤1 at I
      nlinarith [sq_nonneg ((3:ℝ)^(-z.im.valuation)-3)]
    refine ⟨?_,im⟩; rw [← one_mul ‖z.re‖,← two,← norm_mul,
      show (2:K)*z.re=QuadraticAlgebra.trace z+z.im by rw [QuadraticAlgebra.trace_def]; ring]
    rw [two]; exact (Padic.nonarchimedean ..).trans (max_le T im)
  · rintro ⟨R,I⟩; let a : Z := ⟨z.re,R⟩; let b : Z := ⟨z.im,I⟩
    have t : QuadraticAlgebra.trace z=(((2*a-b:Z)):K) := by
      rw [QuadraticAlgebra.trace_def]; push_cast
      change 2*z.re+(-1)*z.im=2*z.re-z.im; ring
    have n : QuadraticAlgebra.norm z=(((a*a-a*b+b*b:Z)):K) := by
      rw [QuadraticAlgebra.norm_def]; push_cast
      change _=z.re*z.re-z.re*z.im+z.im*z.im; ring
    exact ⟨t ▸ (2*a-b).prop,n ▸ (a*a-a*b+b*b).prop⟩

/-- **The three-adic power order of the cube root of 28 glues two residues.**
Over $\mathbb Q_3$, let $u^3=28$ with $u\equiv1\pmod 9$ and $\zeta$ a primitive cube root of unity,
so that $\mathbb Q_3[t]/(t^3-28)\cong\mathbb Q_3\times\mathbb Q_3(\zeta)$ by $t\mapsto(u,u\zeta)$.
The image of $\mathbb Z_3[t]$ consists of the pairs in $\mathbb Z_3\times\mathbb Z_3[\zeta]$ with
equal residues in $\mathbb F_3$. Its index is three. Its conductor has first component $(3)$ and
second component $(1-\zeta)$.

Source: K. Conrad, [*Totally ramified primes and Eisenstein polynomials*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/totram.pdf),
Example 4.5, p. 9. The local product description and conductor calculation are derived. -/
public theorem the_conductor_gluing_in_the_three_adic_power_order_of_the_cube_root_of_twenty_eight :
    let Z := ℤ_[3]; let K := ℚ_[3]; let C := QuadraticAlgebra K (-1) (-1)
    let S := QuadraticAlgebra Z (-1) (-1); let p : Z[X] := X^3-28; let q : K[X] := X^3-28
    IsField C ∧ (∀ w : C, IsIntegral Z w ↔ ‖w.re‖≤1 ∧ ‖w.im‖≤1) ∧
      ∃ (u : Zˣ) (f : AdjoinRoot p →ₐ[Z] Z × S) (g : AdjoinRoot q ≃ₐ[K] K × C),
        u.val^3=28 ∧ toZModPow 2 u.val=1 ∧ Function.Injective f ∧
        f (AdjoinRoot.root p)=(u.val,(⟨0,u.val⟩:S)) ∧
        g (AdjoinRoot.root q)=((u.val:K),(⟨0,(u.val:K)⟩:C)) ∧
        (∀ z : Z × S, z∈Set.range f ↔ toZMod z.1=toZMod (z.2.re+z.2.im)) ∧
        f.range.toSubring.toAddSubgroup.index=3 ∧ ∀ z : Z × S,
        (∀ x : Z × S, z*x∈Set.range f) ↔ (3:Z)∣z.1 ∧ (1-(QuadraticAlgebra.omega:S))∣z.2 := by
  obtain ⟨u,H,M⟩ := cube
  let v := Units.map PadicInt.Coe.ringHom.toMonoidHom u
  have V : v.val^3=28 := by exact_mod_cast congrArg (PadicInt.Coe.ringHom (p:=3)) H
  let F {R : Type} [CommRing R] (w : Rˣ) (W : w.val^3=28) : AdjoinRoot (pol R) →ₐ[R] O R :=
    { eval w W with commutes' := fun _ ↦ AdjoinRoot.lift_of .. }
  have onto : Function.Surjective (F v V) := fun x ↦
     (range v V x).mpr (isUnit_iff_ne_zero.mpr (by norm_num) |>.dvd)
  let g := AlgEquiv.ofBijective (F v V) ⟨inj v V,onto⟩
  refine ⟨isField,integral,u,F u H,g,H,M,inj u H,?_,?_,?_,(whole u H).1,(whole u H).2⟩
  · change eval u H (AdjoinRoot.root (pol Z))=_; exact AdjoinRoot.lift_root ..
  · change eval v V (AdjoinRoot.root (pol K))=(v.val,(⟨0,v.val⟩:B K)); exact AdjoinRoot.lift_root ..
  · intro x; change x∈(eval u H).range ↔ _
    rw [range,← sub_eq_zero,← map_sub,rz,sub_sub]

end MetaMathlibExt
