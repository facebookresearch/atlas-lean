/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Conductor
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! # Two incomparable pure cubic orders and their conductors -/

namespace MetaMathlibExt
open Ideal
variable {S : Type*} [CommRing S]
private abbrev v (a b : S) (i j k : ℤ) : S := i+j*a+k*b
private lemma coordinates (a b : S) (B : Module.Basis (Fin 3) ℤ S) (E : ⇑B = ![1, a, b])
    (i j k : ℤ) : B.equivFun (v a b i j k)=![i,j,k] := by
  have H : v a b i j k=i • B 0+j • B 1+k • B 2 := by simp [E,v,zsmul_eq_mul]
  rw [H]; funext l; simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    Module.Basis.equivFun_apply,Module.Basis.repr_self]; fin_cases l <;> simp
private lemma expand (a b : S) (B : Module.Basis (Fin 3) ℤ S) (E : ⇑B = ![1, a, b]) (z : S) :
    ∃ i j k : ℤ, z=v a b i j k := by
  refine ⟨B.repr z 0,B.repr z 1,B.repr z 2,(B.sum_repr z).symm.trans ?_⟩
  rw [Fin.sum_univ_three]; simp [E,v,zsmul_eq_mul]
private lemma side (a b : S) (B : Module.Basis (Fin 3) ℤ S) (E : ⇑B = ![1, a, b])
    (p q : ℕ) (A : a ^ 2 = p * b) (D : b ^ 2 = q * a) (C : a * b = p * q) :
    let T := Algebra.adjoin ℤ {a}; let I := conductor ℤ a
    (∀ i j k : ℤ, v a b i j k∈T ↔ (p:ℤ)∣k) ∧ T.toSubring.toAddSubgroup.index=p ∧
    I=span {(p:S),a} ∧ ∃ e : S ⧸ I ≃+* DualNumber (ZMod p),
      e (Ideal.Quotient.mk I b)=DualNumber.eps ∧ e (Ideal.Quotient.mk I a)=0 := by
  let T := Algebra.adjoin ℤ {a}
  let g (x : S) : DualNumber (ZMod p) := ⟨B.equivFun x 0,B.equivFun x 2⟩
  have val (i j k : ℤ) : g (v a b i j k)=⟨(i:ZMod p),(k:ZMod p)⟩ := by
    dsimp only [g]; rw [coordinates _ _ _ E]; rfl
  let e : S →+* DualNumber (ZMod p) := {
    toFun := g
    map_one' := by change g 1=⟨1,0⟩; simpa [v] using val 1 0 0
    map_zero' := by change g 0=⟨0,0⟩; simpa [v] using val 0 0 0
    map_add' := fun x y ↦ by
      apply TrivSqZeroExt.ext
      · change (B.equivFun (x+y) 0 : ZMod p)=B.equivFun x 0+B.equivFun y 0
        simp
      · change (B.equivFun (x+y) 2 : ZMod p)=B.equivFun x 2+B.equivFun y 2
        simp
    map_mul' := fun x y ↦ by
      obtain ⟨i,j,k,rfl⟩ := expand _ _ _ E x; obtain ⟨u,w,z,rfl⟩ := expand _ _ _ E y
      have M : v a b i j k * v a b u w z =
          v a b (i*u+p*q*(j*z+k*w)) (i*w+j*u+q*k*z) (i*z+k*u+p*j*w) := by
        dsimp only [v]; push_cast; linear_combination
          (j:S)*w*A+(k:S)*z*D+((j:S)*z+k*w)*C
      rw [M,val,val,val]; apply TrivSqZeroExt.ext
      · change ((i*u+p*q*(j*z+k*w):ℤ):ZMod p)=(i:ZMod p)*u
        push_cast; rw [ZMod.natCast_self]; ring
      · change ((i*z+k*u+p*j*w:ℤ):ZMod p)=(i:ZMod p)*z+k*u
        push_cast; rw [ZMod.natCast_self]; ring }
  have ev (i j k : ℤ) : e (v a b i j k)=⟨(i:ZMod p),(k:ZMod p)⟩ := val ..
  have ea : e a=0 := by change e a=⟨0,0⟩; simpa [v] using ev 0 1 0
  have eb : e b=DualNumber.eps := by change e b=⟨0,1⟩; simpa [v] using ev 0 0 1
  have sur : Function.Surjective e := by
    rintro ⟨r,s⟩; obtain ⟨i,rfl⟩ := ZMod.intCast_surjective r
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective s; exact ⟨_,ev i 0 k⟩
  have mem (x : S) : x∈T ↔ (e x).snd=0 := by
    constructor
    · intro H; induction H using Algebra.adjoin_induction with
      | mem z hz => obtain rfl := Set.mem_singleton_iff.mp hz; simp [ea]
      | algebraMap => simp [eq_intCast]
      | add _ _ _ _ h j => simp [h,j]
      | mul _ _ _ _ h j => simp [TrivSqZeroExt.snd_mul,h,j]
    · obtain ⟨i,j,k,rfl⟩ := expand _ _ _ E x; rw [ev]; intro h
      obtain ⟨l,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h
      have aa : a∈T := Algebra.subset_adjoin (by simp)
      change (i:S)+j*a+_∈T; push_cast; rw [mul_right_comm (p:S),← A]
      exact T.add_mem (T.add_mem (T.intCast_mem _) (T.mul_mem (T.intCast_mem _) aa))
        (T.mul_mem (T.pow_mem aa 2) (T.intCast_mem _))
  have cker : conductor ℤ a=RingHom.ker e := by
    ext x; rw [mem_conductor_iff,RingHom.mem_ker]; constructor
    · intro H; have M := (mem _).mp (H b); have N := (mem _).mp (H 1)
      rw [mul_one] at N; rw [map_mul,eb,DualNumber.snd_mul] at M
      apply TrivSqZeroExt.ext _ N; change (e x).fst=0
      simpa only [DualNumber.snd_eps,DualNumber.fst_eps,mul_one,mul_zero,add_zero] using M
    · intro H y; apply (mem _).mpr; rw [map_mul,H,zero_mul]; rfl
  let I : Ideal S := span {(p:S),a}
  have ip : (p:S)∈I := subset_span (by simp); have ia : a∈I := subset_span (by simp)
  have IK : I=RingHom.ker e := by
    apply le_antisymm (span_le.mpr ?_) ?_
    · rintro _ (rfl|h)
      · change e p=0; rw [map_natCast]; apply TrivSqZeroExt.ext <;> simp
      · obtain rfl := Set.mem_singleton_iff.mp h; exact ea
    · intro x h; obtain ⟨i,j,k,rfl⟩ := expand _ _ _ E x; change e _=0 at h; rw [ev] at h
      obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd i p).mp (congrArg TrivSqZeroExt.fst h)
      obtain ⟨w,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp (congrArg TrivSqZeroExt.snd h)
      dsimp [v]; push_cast; exact I.add_mem (I.add_mem (I.mul_mem_right _ ip) (I.mul_mem_left _ ia))
        (I.mul_mem_right _ (I.mul_mem_right _ ip))
  refine ⟨fun i j k ↦ (mem _).trans ?_,?_,cker.trans IK.symm,?_⟩
  · rw [ev]; exact ZMod.intCast_zmod_eq_zero_iff_dvd ..
  · let f := (TrivSqZeroExt.sndHom (ZMod p) (ZMod p)).toAddMonoidHom.comp e.toAddMonoidHom
    have K : T.toSubring.toAddSubgroup=f.ker := by ext x; exact mem x
    have F : Function.Surjective f := fun y ↦ by
      obtain ⟨x,H⟩ := sur ⟨0,y⟩; exact ⟨x,congrArg TrivSqZeroExt.snd H⟩
    rw [show (Algebra.adjoin ℤ {a}).toSubring.toAddSubgroup=f.ker from K,AddSubgroup.index_eq_card]
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f F).toEquiv).trans
      (Nat.card_zmod p)
  · rw [cker]; exact ⟨RingHom.quotientKerEquivOfSurjective sur,eb,ea⟩

/-- **Two incomparable pure cubic power orders have dual-number conductor quotients.**
Let $S$ be a commutative ring with $\mathbb Z$-basis $1,α,β$ satisfying $α^2=2β$, $β^2=3α$ and
$αβ=6$; then $α^3=12$ and $β^3=18$. The power orders $\mathbb Z[α]$ and $\mathbb Z[β]$ have
indices two and three in $S$, neither contains the generator of the other, and their sum is
$S$. The element $γ=α+β$ generates $S$, satisfies $γ^3-18γ-30=0$, and gives $α=γ^2-2γ-12$
and $β=3γ-γ^2+12$. An element $i+jα+kβ$ lies in $\mathbb Z[α]\cap\mathbb Z[β]$ if and only if
$3\mid j$ and $2\mid k$. The conductor of $\mathbb Z[α]$ in $S$ is $(2,α)$ and that of
$\mathbb Z[β]$ is $(3,β)$. The quotients of $S$ by these ideals are isomorphic to the dual
numbers over $\mathbb F_2$ and $\mathbb F_3$ respectively, by isomorphisms sending $(α,β)$ to
$(0,ε)$ and to $(ε,0)$.

Source: K. Conrad, [*Dedekind’s index theorem*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/dedekind-index-thm.pdf),
Examples 4.4–4.5, p. 9. The conductor ideals, residue maps, intersection criterion and the
identities for $γ$, $α$ and $β$ are derived here. -/
public theorem incomparable_pure_cubic_power_orders_and_their_two_conductors
    (a b : S) (B : Module.Basis (Fin 3) ℤ S) (basis : ⇑B = ![1, a, b])
    (A : a ^ 2 = 2 * b) (D : b ^ 2 = 3 * a) (C : a * b = 6) :
    let X := Algebra.adjoin ℤ {a}; let Y := Algebra.adjoin ℤ {b}; let g := a+b
    a^3=12 ∧ b^3=18 ∧ X.toSubring.toAddSubgroup.index=2 ∧ Y.toSubring.toAddSubgroup.index=3 ∧
    a∉Y ∧ b∉X ∧ X.toSubmodule ⊔ Y.toSubmodule=⊤ ∧ Algebra.adjoin ℤ {g}=⊤ ∧
    g^3-18*g-30=0 ∧ a=g^2-2*g-12 ∧ b=3*g-g^2+12 ∧
    (∀ i j k : ℤ, (i:S)+j*a+k*b∈X⊓Y ↔ (3:ℤ)∣j ∧ (2:ℤ)∣k) ∧
    conductor ℤ a=span {(2:S),a} ∧ conductor ℤ b=span {(3:S),b} ∧
    (∃ e : S ⧸ conductor ℤ a ≃+* DualNumber (ZMod 2), e (Quotient.mk _ b)=DualNumber.eps ∧
      e (Quotient.mk _ a)=0) ∧ ∃ e : S ⧸ conductor ℤ b ≃+* DualNumber (ZMod 3),
      e (Quotient.mk _ a)=DualNumber.eps ∧ e (Quotient.mk _ b)=0 := by
  let X := Algebra.adjoin ℤ {a}; let Y := Algebra.adjoin ℤ {b}; let g := a+b
  obtain ⟨M,I,P,H⟩ := side a b B basis 2 3 A D (by norm_num; exact C)
  let B' := B.reindex (Equiv.swap (1:Fin 3) 2)
  have E : ⇑B'=![1,b,a] := by funext i; rw [Module.Basis.reindex_apply,basis]; fin_cases i <;> rfl
  obtain ⟨N,J,Q,L⟩ := side b a B' E 3 2 D A (by rw [mul_comm b a,C]; norm_num)
  have perm (i j k : ℤ) : v a b i j k=v b a i k j := by dsimp [v]; ring
  have aa : a∈X := Algebra.subset_adjoin (by simp); have bb : b∈Y := Algebra.subset_adjoin (by simp)
  have e1 : a=g^2-2*g-12 := by dsimp [g]; linear_combination -A-D-2*C
  have e2 : b=3*g-g^2+12 := by dsimp [g]; linear_combination A+D+2*C
  have both (T : Subalgebra ℤ S) (ha : a∈T) (hb : b∈T) (z : S) : z∈T := by
    obtain ⟨i,j,k,rfl⟩ := expand _ _ _ basis z; exact T.add_mem (T.add_mem (T.intCast_mem _)
      (T.mul_mem (T.intCast_mem _) ha)) (T.mul_mem (T.intCast_mem _) hb)
  refine ⟨by linear_combination a*A+2*C,by linear_combination b*D+3*C,I,J,?_,?_,?_,?_,?_,e1,e2,
    ?_,P,Q,H,L⟩
  · simpa only [v,Int.cast_zero,Int.cast_one,zero_mul,one_mul,zero_add] using
      (mt (N 0 0 1).mp (by decide))
  · simpa only [v,Int.cast_zero,Int.cast_one,zero_mul,one_mul,zero_add] using
      (mt (M 0 0 1).mp (by decide))
  · apply top_unique; intro z _; obtain ⟨i,j,k,rfl⟩ := expand _ _ _ basis z
    exact Submodule.mem_sup.mpr ⟨_,X.add_mem (X.intCast_mem i) (X.mul_mem (X.intCast_mem j) aa),
      _,Y.mul_mem (Y.intCast_mem k) bb,rfl⟩
  · let T := Algebra.adjoin ℤ {g}; have G : g∈T := Algebra.subset_adjoin (by simp)
    apply top_unique; intro z _; apply both T _ _ z
    · rw [e1]; exact T.sub_mem (T.sub_mem (T.pow_mem G 2) (T.mul_mem (by simp) G)) (by simp)
    · rw [e2]; exact T.add_mem (T.sub_mem (T.mul_mem (by simp) G) (T.pow_mem G 2)) (by simp)
  · linear_combination a*A+b*D+5*C+3*(a+b)*C
  · intro i j k; change (v a b i j k∈X ∧ v a b i j k∈Y) ↔ _; rw [M,perm,N,and_comm]; norm_num

end MetaMathlibExt
