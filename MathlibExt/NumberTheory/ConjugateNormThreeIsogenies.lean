/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic

/-!
# Two conjugate kernels of order three over the order of discriminant minus twenty

Write $s^2=-5$. The ideals $(3,s-1)$ and $(3,s+1)$ have product $(3)$, while the
square of the first is $(2+s)$. The resulting over-lattices of $\mathbb Z[s]$ have
generators $(s+1)/3$ and $(s-1)/3$. Their target tori are isomorphic, although the
kernels in the common source torus are different.
-/

namespace MathlibExt.NumberTheory
noncomputable section
private abbrev O := QuadraticAlgebra ℤ (-5) 0
private abbrev t : O := (⟨0,1⟩ : O)
private lemma ideals :
    let P : Ideal O := Ideal.span {3,t-1}; let Q : Ideal O := Ideal.span {3,t+1}
    P*Q = Ideal.span {3} ∧ P^2 = Ideal.span {2+t} ∧ ¬ ∃ x : O, x.norm=3 := by
  intro P Q
  have tt : t*t = -5 := by ext <;> rfl
  have t2 : t^2 = -5 := by rw [sq,tt]
  have p3 : (3:O) ∈ P := Ideal.subset_span (by simp)
  have pm : t-1 ∈ P := Ideal.subset_span (by simp)
  have q3 : (3:O) ∈ Q := Ideal.subset_span (by simp)
  have qp : t+1 ∈ Q := Ideal.subset_span (by simp)
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_,?_⟩
  · dsimp [P,Q]; rw [Ideal.span_pair_mul_span_pair,Ideal.span_le]; intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨-2,by linear_combination t2⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    convert (P*Q).add_mem (Ideal.mul_mem_mul p3 q3)
      (Ideal.mul_mem_mul pm qp) using 1; linear_combination -t2
  · dsimp [P]; rw [sq,Ideal.span_pair_mul_span_pair,Ideal.span_le]; intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> rw [SetLike.mem_coe,Ideal.mem_span_singleton]
    · exact ⟨2-t,by linear_combination t2⟩
    · exact ⟨1+t,by linear_combination -t2⟩
    · exact ⟨1+t,by linear_combination -t2⟩
    · exact ⟨-2,by linear_combination t2⟩
  · rw [sq,Ideal.span_singleton_le_iff_mem]
    convert (P*P).add_mem ((P*P).add_mem (Ideal.mul_mem_mul p3 p3) (Ideal.mul_mem_mul p3 pm))
      (Ideal.mul_mem_mul pm pm) using 1; linear_combination -t2
  · rintro ⟨x,h⟩; change x.re*x.re+0*x.re*x.im-(-5)*x.im*x.im=3 at h
    have hz : x.im=0 := by by_contra ne; nlinarith [sq_nonneg x.re,sq_pos_of_ne_zero ne]
    rw [hz] at h; have : -2 ≤ x.re ∧ x.re ≤ 2 := by constructor <;> nlinarith [sq_nonneg x.re]
    obtain ⟨lo,hi⟩ := this; interval_cases x.re <;> norm_num at h

/-- The conjugate integral ideals above three multiply to `(3)`; the first has principal
square but is not itself principal. -/
public theorem minusFive_conjugate_three_ideal_certificate :
    let R := QuadraticAlgebra ℤ (-5) 0
    let w : R := ⟨0,1⟩
    let I : Ideal R := Ideal.span {3,w-1}; let J : Ideal R := Ideal.span {3,w+1}
    I*J = Ideal.span {3} ∧ I^2 = Ideal.span {2+w} ∧ ∀ u, I ≠ Ideal.span {u} := by
  intro R w I J
  obtain ⟨ij,sqI,absent⟩ := ideals
  refine ⟨ij,sqI,?_⟩; intro u he
  change I^2 = Ideal.span {2+w} at sqI
  rw [he,sq,Ideal.span_singleton_mul_span_singleton] at sqI
  have divs (x y : R) (eq : Ideal.span {x} = Ideal.span {y}) : x.norm ∣ y.norm := by
    have hy : y ∈ Ideal.span {x} := eq ▸ Ideal.subset_span (Set.mem_singleton y)
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hy; exact ⟨v.norm,by rw [hv,map_mul]⟩
  have d1 := divs _ _ sqI; have d2 := divs _ _ sqI.symm
  have nine : (2+w).norm=9 := rfl
  rw [nine,map_mul] at d1 d2
  have nat := Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr d1) (Int.natAbs_dvd_natAbs.mpr d2)
  rw [Int.natAbs_mul] at nat; norm_num at nat
  have pos : 0 ≤ u.norm := by
    change 0 ≤ u.re*u.re+0*u.re*u.im-(-5)*u.im*u.im; nlinarith [sq_nonneg u.re,sq_nonneg u.im]
  apply absent; refine ⟨u,?_⟩
  have h9 : (u.norm.natAbs:ℤ)*u.norm.natAbs=9 := by exact_mod_cast nat
  rw [Int.natCast_natAbs,abs_of_nonneg pos] at h9; nlinarith

/-- The period group spanned by $1$ and $z$. -/
@[expose] public def quadraticPeriodGroup (z : ℂ) : AddSubgroup ℂ :=
  (Submodule.span ℤ ({1,z} : Set ℂ)).toAddSubgroup
private lemma memLat {z w : ℂ} : w ∈ quadraticPeriodGroup z ↔ ∃ m n : ℤ, (m:ℂ)+n*z=w := by
  change w ∈ Submodule.span ℤ ({1,z} : Set ℂ) ↔ _
  simp [Submodule.mem_span_pair,zsmul_eq_mul]
private def projection {A B : AddSubgroup ℂ} (h : A ≤ B) : ℂ ⧸ A →+ ℂ ⧸ B :=
  QuotientAddGroup.map A B (AddMonoidHom.id _) h
private lemma kerProj {s v : ℂ} (inc : quadraticPeriodGroup s ≤ quadraticPeriodGroup v) :
    (projection inc).ker = AddSubgroup.zmultiples (QuotientAddGroup.mk v) := by
  ext x; induction x using QuotientAddGroup.induction_on with
  | _ x =>
    change (QuotientAddGroup.mk x : ℂ ⧸ quadraticPeriodGroup v) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff,memLat,AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨m,n,rfl⟩; refine ⟨n,?_⟩
      rw [← QuotientAddGroup.mk_zsmul,QuotientAddGroup.eq_iff_sub_mem,memLat,zsmul_eq_mul]
      exact ⟨-m,0,by push_cast; ring⟩
    · rintro ⟨n,h⟩; rw [← QuotientAddGroup.mk_zsmul,QuotientAddGroup.eq_iff_sub_mem] at h
      have h' := (quadraticPeriodGroup v).sub_mem ((quadraticPeriodGroup v).zsmul_mem
        (show v ∈ quadraticPeriodGroup v from memLat.mpr ⟨0,1,by simp⟩) n) (inc h)
      apply memLat.mp; simpa using h'

/-- **Conjugate degree-three CM isogenies can share their target but have distinct kernels.**
For $s^2=-5$ nonreal, take the source $\mathbb C/(\mathbb Z+\mathbb Z s)$. The identity on the plane
induces projections to $\mathbb C/(\mathbb Z+\mathbb Z\frac{s+1}{3})$ and $\mathbb C/(\mathbb
Z+\mathbb Z\frac{s-1}{3})$. Their kernels both have order three and differ, and multiplication by
$(2+s)/3$ is an isomorphism between the two target tori.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 21,
Remark 21.6, p. 3, <https://math.mit.edu/classes/18.783/2019/LectureNotes21.pdf>.
The order, the prime and the explicit homothety are the derived instance of that example. -/
public theorem minusFive_conjugate_norm_three_isogenies_have_distinct_kernels_and_isomorphic_targets
    (s : ℂ) (hs : s ^ 2 = -5) (him : s.im ≠ 0) :
    let O := quadraticPeriodGroup s; let a := (s+1)/3; let b := (s-1)/3
    let A := quadraticPeriodGroup a; let B := quadraticPeriodGroup b
    ∃ (f : ℂ ⧸ O →+ ℂ ⧸ A) (g : ℂ ⧸ O →+ ℂ ⧸ B) (e : (ℂ ⧸ A) ≃+ (ℂ ⧸ B)),
      (∀ z : ℂ, f (QuotientAddGroup.mk z) = QuotientAddGroup.mk z ∧
        g (QuotientAddGroup.mk z) = QuotientAddGroup.mk z ∧
        e (QuotientAddGroup.mk z) = QuotientAddGroup.mk ((2+s)/3*z)) ∧
      f.ker ≠ g.ker ∧ Nat.card f.ker=3 ∧ Nat.card g.ker=3 := by
  intro O a b A B
  have inc (c : ℤ) : O ≤ quadraticPeriodGroup ((s+c)/3) := by
    intro x hx; obtain ⟨m,n,rfl⟩ := memLat.mp hx
    exact memLat.mpr ⟨m-n*c,3*n,by push_cast; ring⟩
  have ha : O ≤ A := by simpa [A,a] using inc 1
  have hb : O ≤ B := by simpa [B,b,sub_eq_add_neg] using inc (-1)
  let u := (2+s)/3; let v := (2-s)/3
  have uv : u*v=1 := by dsimp [u,v]; linear_combination -hs/9
  have ab : u*a=b := by dsimp [u,a,b]; linear_combination hs/9
  have AtoB : ∀ x ∈ A, u*x ∈ B := by
    rintro x hx; obtain ⟨m,n,rfl⟩ := memLat.mp hx
    refine memLat.mpr ⟨m,m+n,?_⟩; push_cast; dsimp [a,b,u]; linear_combination -(n:ℂ)*hs/9
  have BtoA : ∀ x ∈ B, v*x ∈ A := by
    rintro x hx; obtain ⟨m,n,rfl⟩ := memLat.mp hx
    refine memLat.mpr ⟨m,n-m,?_⟩; push_cast; dsimp [a,b,v]; linear_combination (n:ℂ)*hs/9
  let h := QuotientAddGroup.map A B (LinearMap.mulLeft ℤ u).toAddMonoidHom (fun x hx ↦ AtoB x hx)
  let k := QuotientAddGroup.map B A (LinearMap.mulLeft ℤ v).toAddMonoidHom (fun x hx ↦ BtoA x hx)
  let e : (ℂ ⧸ A) ≃+ (ℂ ⧸ B) := {
    toFun := h
    invFun := k
    map_add' := h.map_add
    left_inv x := by
      induction x using QuotientAddGroup.induction_on with
      | _ z => change QuotientAddGroup.mk (v*(u*z)) = _; rw [mul_left_comm,← mul_assoc,uv,one_mul]
    right_inv x := by
      induction x using QuotientAddGroup.induction_on with
      | _ z => change QuotientAddGroup.mk (u*(v*z)) = _; rw [← mul_assoc,uv,one_mul] }
  refine ⟨projection ha,projection hb,e,fun z ↦ ⟨rfl,rfl,rfl⟩,?_,?_,?_⟩
  · intro eq; have ka : (QuotientAddGroup.mk a : ℂ ⧸ O) ∈ (projection ha).ker :=
      by
        change (QuotientAddGroup.mk a : ℂ ⧸ A) = 0
        rw [QuotientAddGroup.eq_zero_iff]; exact memLat.mpr ⟨0,1,by simp⟩
    rw [eq] at ka; change (QuotientAddGroup.mk a : ℂ ⧸ B) = 0 at ka
    rw [QuotientAddGroup.eq_zero_iff] at ka
    obtain ⟨m,n,hn⟩ := memLat.mp ka
    change (m:ℂ)+n*((s-1)/3)=(s+1)/3 at hn
    have H : (3*m:ℂ)+(n:ℂ)*(s-1)=s+1 := by linear_combination 3*hn
    have im : (n:ℝ)*s.im=s.im := by simpa [Complex.mul_im] using congrArg Complex.im H
    have nz : n=1 := by
      exact_mod_cast (mul_right_cancel₀ him (show (n:ℝ)*s.im=1*s.im by simpa using im))
    subst n; have eqm : (3:ℂ)*m=2 := by linear_combination H
    have : (3:ℤ)*m=2 := by exact_mod_cast eqm
    omega
  all_goals
    rw [kerProj,Nat.card_zmultiples]; apply addOrderOf_eq_prime (p := 3)
    · rw [← QuotientAddGroup.mk_nsmul,QuotientAddGroup.eq_zero_iff,memLat,nsmul_eq_mul]
      first | exact ⟨1,1,by dsimp [a,b]; ring1⟩ | exact ⟨-1,1,by dsimp [a,b]; ring1⟩
    · intro zero; rw [QuotientAddGroup.eq_zero_iff] at zero
      obtain ⟨m,n,H⟩ := memLat.mp zero
      have im := congrArg Complex.im H
      have imag : (n:ℝ)*s.im=s.im/3 := by
        simpa [a,b,Complex.mul_im,Complex.div_ofNat_im] using im
      have h : (3:ℝ)*n=1 := mul_right_cancel₀ him (by linear_combination 3*imag)
      have : (3:ℤ)*n=1 := by exact_mod_cast h
      omega

end
end MathlibExt.NumberTheory
