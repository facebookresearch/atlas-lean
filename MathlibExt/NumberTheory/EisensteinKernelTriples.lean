/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Nonhorizontal kernels at the Eisenstein vertex of the ordinary isogeny graph

In the basis $1,\rho$ multiplication by $\rho$ acts by $(x,y)\mapsto(-y,x-y)$.
Use the projective slope $-x/y$, allowing infinity. On this projective line the action
cycles infinity, zero and minus one; elsewhere it is $u\mapsto-1/(1+u)$. Its fixed
points are the nonidentity cube roots of unity. Every other cycle has length three.
-/

namespace MathlibExt.NumberTheory
noncomputable section
open UpperHalfPlane
private abbrev r : ℂ := ρ
/-- The additive period lattice of the Eisenstein integers. -/
@[expose] public def eisensteinPeriods : AddSubgroup ℂ :=
  (Submodule.span ℤ ({1,(ρ:ℂ)} : Set ℂ)).toAddSubgroup
private abbrev Tor := ℂ ⧸ eisensteinPeriods
private lemma memE {x : ℂ} : x ∈ eisensteinPeriods ↔ ∃ m n : ℤ, (m:ℂ)+n*r=x := by
  change x ∈ Submodule.span ℤ ({1,r} : Set ℂ) ↔ _; simp [Submodule.mem_span_pair,zsmul_eq_mul]
private lemma rotPres : ∀ z ∈ eisensteinPeriods, r*z ∈ eisensteinPeriods := by
  intro z hz; obtain ⟨m,n,rfl⟩ := memE.mp hz
  exact memE.mpr ⟨-n,m-n,by push_cast; linear_combination -(n:ℂ)*ρ_sq⟩
/-- Multiplication by the third root on the complex torus. -/
public def eisensteinRotation : ℂ ⧸ eisensteinPeriods →+ ℂ ⧸ eisensteinPeriods :=
  QuotientAddGroup.map _ _ (LinearMap.mulLeft ℤ (ρ:ℂ)).toAddMonoidHom (fun x hx ↦ rotPres x hx)
variable (p : ℕ) [Fact p.Prime]
private abbrev k := ZMod p
private def per (z : ℂ) (h : z ∈ eisensteinPeriods) : k p →+ Tor :=
  ZMod.lift p ⟨(zmultiplesHom Tor (QuotientAddGroup.mk (z/p))),by
    change (p:ℤ) • (QuotientAddGroup.mk (z/p) : Tor) = 0
    rw [← QuotientAddGroup.mk_zsmul,QuotientAddGroup.eq_zero_iff,zsmul_eq_mul]
    push_cast; have nz : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rwa [show (p:ℂ)*(z/p)=z by field_simp]⟩
private def coord : (k p × k p) →+ Tor :=
  (per p 1 (memE.mpr ⟨1,0,by simp⟩)).coprod (per p r (memE.mpr ⟨0,1,by simp⟩))
private lemma coordCast (m n : ℤ) : coord p (m,n) = QuotientAddGroup.mk (((m:ℂ)+n*r)/p) := by
  change per p 1 (memE.mpr ⟨1,0,by simp⟩) (m:k p) +
    per p r (memE.mpr ⟨0,1,by simp⟩) (n:k p) = _
  simp only [per,ZMod.lift_coe,zmultiplesHom_apply,← QuotientAddGroup.mk_zsmul,
    ← QuotientAddGroup.mk_add,zsmul_eq_mul]; congr 1; ring
private lemma coordInj : Function.Injective (coord p) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp; apply bot_unique
  rintro ⟨x,y⟩ h
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x; obtain ⟨n,rfl⟩ := ZMod.intCast_surjective y
  change coord p ((m:k p),(n:k p)) = 0 at h
  rw [coordCast,QuotientAddGroup.eq_zero_iff,memE] at h
  obtain ⟨a,b,h⟩ := h; have nz : (p:ℂ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have E := (eq_div_iff nz).mp h
  have I := congrArg Complex.im E
  have nEq : b*(p:ℤ)=n := by
    apply Int.cast_injective (α := ℝ); push_cast
    apply mul_right_cancel₀ (show r.im ≠ 0 from ρ.im_ne_zero)
    simpa [Complex.mul_im,mul_right_comm,mul_assoc] using I
  have mEq : a*(p:ℤ)=m := by
    apply Int.cast_injective (α := ℂ); push_cast
    rw [← nEq] at E; push_cast at E; linear_combination E
  change ((m:k p),(n:k p))=0; rw [← mEq,← nEq]; simp
private lemma liftTors (z : Tor) (hz : p • z = 0) : ∃ w, coord p w=z := by
  induction z using QuotientAddGroup.induction_on with
  | _ z =>
    rw [← QuotientAddGroup.mk_nsmul,QuotientAddGroup.eq_zero_iff,nsmul_eq_mul,memE] at hz
    obtain ⟨m,n,h⟩ := hz; refine ⟨(m,n),?_⟩; rw [coordCast,h]; congr 1
    field_simp [(Fact.out : p.Prime).ne_zero]
private def rotate (w : k p × k p) : k p × k p := (-w.2,w.1-w.2)
private lemma intertwine (w : k p × k p) : eisensteinRotation (coord p w)=coord p (rotate p w) := by
  obtain ⟨x,y⟩ := w; obtain ⟨m,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨n,rfl⟩ := ZMod.intCast_surjective y
  change eisensteinRotation (coord p (_,_)) = coord p (-_,_ - _)
  rw [← Int.cast_neg,← Int.cast_sub,coordCast,coordCast]
  change QuotientAddGroup.mk (r*_) = _; congr 1; push_cast; linear_combination (n:ℂ)/p*ρ_sq
private def gen : Option (k p) → k p × k p
  | none => (1,0)
  | some u => (-u,1)
private def line (j : Option (k p)) := AddSubgroup.zmultiples (gen p j)
private lemma inLine (j : Option (k p)) (w : k p × k p) :
    w ∈ line p j ↔ match j with | none => w.2=0 | some u => w.1= -u*w.2 := by
  rw [line,AddSubgroup.mem_zmultiples_iff]; cases j with
  | none =>
    constructor
    · rintro ⟨n,rfl⟩; simp [gen]
    · intro h; obtain ⟨n,hn⟩ := ZMod.intCast_surjective w.1
      refine ⟨n,Prod.ext ?_ ?_⟩ <;> simp [gen,zsmul_eq_mul,hn,h]
  | some u =>
    constructor
    · rintro ⟨n,rfl⟩; simp [gen,zsmul_eq_mul,mul_comm]
    · intro h; obtain ⟨n,hn⟩ := ZMod.intCast_surjective w.2
      refine ⟨n,Prod.ext ?_ ?_⟩ <;> simp [gen,zsmul_eq_mul,hn,h,mul_comm]
private lemma lineInj : Function.Injective (line p) := by
  intro i j h; have mem := (inLine p j (gen p i)).mp (h ▸ AddSubgroup.mem_zmultiples _)
  cases i <;> cases j <;> simp_all [gen]
private def turn : Option (k p) → Option (k p)
  | none => some 0
  | some u => if u+1=0 then none else some (-(u+1)⁻¹)
private lemma three (w) : turn p (turn p (turn p w))=w := by
  cases w with
  | none => simp [turn]
  | some u =>
    by_cases z : u=0
    · simp [turn,z]
    by_cases h : u+1=0
    · have : u= -1 := by linear_combination h
      simp [turn,this]
    have u1 : -(u+1)⁻¹+1≠0 := by intro h'; field_simp at h'; exact z (by linear_combination h')
    have a : -(-(u+1)⁻¹+1)⁻¹+1≠0 := by intro h'; field_simp at h'; grind
    simp only [turn,ite_eq_right h,ite_eq_right u1,ite_eq_right a,Option.some.injEq]
    have mid : -(u+1)⁻¹+1 = u/(u+1) := by field_simp; ring
    rw [mid,inv_div]; have third : -((u+1)/u)+1= -(1/u) := by field_simp; ring
    rw [third]; simp
private def cycle : Equiv.Perm (Option (k p)) :=
  ⟨turn p,fun j ↦ turn p (turn p j),three p,three p⟩
private lemma trLine (i) (w : k p × k p) : rotate p w ∈ line p (turn p i) ↔ w ∈ line p i := by
  rw [inLine,inLine]; cases i with
  | none => simp [turn,rotate]
  | some u =>
    dsimp [turn]; split_ifs with h
    · have : u= -1 := by linear_combination h
      simp [rotate,this,sub_eq_zero]
    · change -w.2 = -(-(u+1)⁻¹)*(w.1-w.2) ↔ _
      simp only [neg_neg]; rw [inv_mul_eq_div,eq_div_iff h]
      constructor <;> intro e <;> linear_combination -e
private lemma fix_iff (u : k p) : turn p (some u) = some u ↔ u^2+u+1=0 := by
  dsimp [turn]; split_ifs with h
  · have : u= -1 := by linear_combination h
    simp [this]
  · simp only [Option.some.injEq]; rw [neg_eq_iff_eq_neg,inv_eq_one_div,div_eq_iff h]
    constructor <;> intro e <;> linear_combination e
private lemma count (hp : 5 ≤ p) :
    (cycle p).cycleType = Multiset.replicate (if p%3=1 then (p-1)/3 else (p+1)/3) 3 := by
  classical
  have ord : orderOf (cycle p)=3 := orderOf_eq_prime (by apply Equiv.ext; intro j; exact three p j)
    (fun h ↦ by have e := Equiv.congr_fun h none; contradiction)
  obtain ⟨n,h⟩ := (cycle p).cycleType_prime_order (ord ▸ Nat.prime_three)
  rw [ord] at h
  let U := (powMonoidHom 3 : (k p)ˣ →* (k p)ˣ).ker
  let U' := {z : U // z.val ≠ 1}
  have ff : Function.fixedPoints (cycle p) ≃ U' := by
    let back (z : U') : Function.fixedPoints (cycle p) := ⟨some (z.val.val : k p),by
      apply (fix_iff p _).mpr
      have e := congrArg Units.val z.val.property
      change (z.val.val : k p)^3=1 at e
      have nz : (z.val.val : k p)-1 ≠ 0 := sub_ne_zero.mpr (fun eq ↦ z.property (Units.ext eq))
      apply mul_left_cancel₀ nz; linear_combination e⟩
    refine ⟨fun x ↦ ?_,back,?_,?_⟩
    · obtain ⟨j,hj⟩ := x; cases j with
      | none => contradiction
      | some u =>
        have H := (fix_iff p u).mp hj
        have nz : u≠0 := fun e ↦ by simp [e] at H
        refine ⟨⟨Units.mk0 u nz,Units.ext ?_⟩,?_⟩
        · change u^3=1; linear_combination (u-1)*H
        · intro e; have eu : u=1 := congrArg Units.val e
          rw [eu] at H; norm_num at H; have z : (3 : k p) ≠ 0 := by
            exact fun z ↦ (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
              ((ZMod.natCast_eq_zero_iff 3 p).mp z)
          exact z (by linear_combination H)
    · rintro ⟨j,hj⟩; cases j <;> first | rfl | contradiction
    · intro u; apply Subtype.ext; apply Subtype.ext; apply Units.ext; rfl
  have cu : Nat.card U = (p-1).gcd 3 := by
    simpa [U,k,Nat.card_eq_fintype_card,Nat.totient_prime (Fact.out : p.Prime)] using
       IsCyclic.card_powMonoidHom_ker (G := (k p)ˣ) 3
  have c' : Nat.card U'=Nat.card U-1 := by classical simp [U',Nat.card_eq_fintype_card]
  have F := (cycle p).card_fixedPoints; rw [h,Multiset.sum_replicate] at F
  have small := (cycle p).sum_cycleType_le; rw [h,Multiset.sum_replicate] at small
  have val := Nat.card_congr ff; rw [c',cu,Nat.card_eq_fintype_card] at val
  simp only [Fintype.card_option,k,ZMod.card,nsmul_eq_mul] at F small
  rw [F] at val
  change (n+1)*3 ≤ p+1 at small
  change p+1-(n+1)*3 = (p-1).gcd 3-1 at val
  rw [h]; congr 1; by_cases z : p%3=1
  · have e : (p-1).gcd 3=3 := Nat.gcd_eq_right (by omega)
    rw [e] at val; simp only [ite_eq_left z]; omega
  · have e : (p-1).gcd 3=1 := Nat.Coprime.gcd_eq_one
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).symm
    rw [e] at val; simp only [ite_eq_right z]; omega

/-- **Nonhorizontal cyclic kernels on the Eisenstein torus occur in triples.** For a prime $p\ge5$,
label the $p+1$ cyclic subgroups of order $p$ of $\mathbb C/\mathbb Z[\omega]$ by slopes in $\mathbb
P^1(\mathbb F_p)$. Multiplication by $\omega$ permutes them as $(p-1)/3$ disjoint $3$-cycles if
$p\equiv1\pmod3$ and $(p+1)/3$ if $p\equiv2\pmod3$; the fixed labels are the horizontal ones.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 23,
Remarks 23.2 and 23.12, pp. 1–2 and 7,
<https://math.mit.edu/classes/18.783/2019/LectureNotes23.pdf>.
This is the complex Eisenstein-period model for primes at least five. -/
public theorem eisenstein_nonhorizontal_isogeny_kernels_form_triples (hp : 5 ≤ p) :
    ∃ (K : Option (ZMod p) → AddSubgroup (ℂ ⧸ eisensteinPeriods))
      (σ : Equiv.Perm (Option (ZMod p))),
      Function.Injective K ∧ (∀ j, Nat.card (K j)=p) ∧
      (∀ z : ℂ ⧸ eisensteinPeriods, addOrderOf z=p → ∃ j, AddSubgroup.zmultiples z=K j) ∧
      (∀ j, (K j).map eisensteinRotation = K (σ j)) ∧
      σ.cycleType=Multiset.replicate (if p%3=1 then (p-1)/3 else (p+1)/3) 3 := by
  classical
  let K := fun j ↦ (line p j).map (coord p)
  refine ⟨K,cycle p,?_,?_,?_,?_,count p hp⟩
  · exact (AddSubgroup.map_injective (coordInj p)).comp (lineInj p)
  · intro j; change Nat.card ((AddSubgroup.zmultiples _).map _)=_
    rw [AddMonoidHom.map_zmultiples,Nat.card_zmultiples]; apply addOrderOf_eq_prime
    · rw [← map_nsmul,show p • gen p j=0 from by ext <;> simp [nsmul_eq_mul],map_zero]
    · intro eq; have := coordInj p (eq.trans (coord p).map_zero.symm)
      cases j <;> simp [gen] at this
  · intro z hz; obtain ⟨⟨x,y⟩,rfl⟩ := liftTors p z (by rw [← hz,addOrderOf_nsmul_eq_zero])
    have vec : (x,y) ≠ (0 : k p × k p) := by
      rintro eq; rw [eq,map_zero,addOrderOf_zero] at hz; omega
    suffices ex : ∃ j, AddSubgroup.zmultiples (x,y) = line p j by
      obtain ⟨j,e⟩ := ex; exact ⟨j,by dsimp [K]; rw [← e,AddMonoidHom.map_zmultiples]⟩
    let j : Option (k p) := if y=0 then none else some (-x/y)
    have m : (x,y) ∈ line p j := by rw [inLine]; by_cases z : y=0 <;> simp [j,z,field]
    refine ⟨j,le_antisymm (AddSubgroup.zmultiples_le.mpr m) (AddSubgroup.zmultiples_le.mpr ?_)⟩
    rw [AddSubgroup.mem_zmultiples_iff]; by_cases zy : y=0
    · subst y; have xn : x ≠ 0 := fun h ↦ vec (by simp [h])
      obtain ⟨n,hn⟩ := ZMod.intCast_surjective x⁻¹
      exact ⟨n,by ext <;> simp [j,gen,zsmul_eq_mul,hn,xn]⟩
    · obtain ⟨n,hn⟩ := ZMod.intCast_surjective y⁻¹
      exact ⟨n,by ext <;> simp [j,gen,zsmul_eq_mul,hn,zy,div_eq_inv_mul]⟩
  · intro j; ext z; constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩; rw [intertwine]; exact ⟨_,(trLine p j w).mpr hw,rfl⟩
    · rintro ⟨w,hw,rfl⟩; let v : k p × k p := (w.2-w.1,-w.1)
      have eq : rotate p v=w := by ext <;> simp [rotate,v]
      exact ⟨coord p v,⟨v,(trLine p j v).mp (eq ▸ hw),rfl⟩,(intertwine p v).trans (congrArg _ eq)⟩

end
end MathlibExt.NumberTheory
