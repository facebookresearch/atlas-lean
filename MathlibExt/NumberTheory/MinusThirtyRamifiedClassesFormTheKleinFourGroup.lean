/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Zsqrtd.Basic
import MathlibExt.NumberTheory.NumberField.QuadraticOrderFormClasses
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! # The ramified classes of the quadratic field of radicand minus thirty -/

namespace MetaMathlibExt
open NumberField Module Ideal
open scoped nonZeroDivisors
private abbrev ZR := Zsqrtd (-30)
private lemma sf : Squarefree (-30:ℤ) := by
  rw [← Int.squarefree_natAbs]; change Squarefree (2*(3*5):ℕ)
  rw [Nat.squarefree_mul_iff,Nat.squarefree_mul_iff]
  exact ⟨by decide,Nat.prime_two.squarefree,by decide,Nat.prime_three.squarefree,
    (show Nat.Prime 5 by decide).squarefree⟩

private lemma cardinal {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    {s : 𝓞 K} (hs : s ^ 2 = -30) : classNumber K=4 := by
  have h : (s:K)^2= -30 := by exact_mod_cast congrArg Subtype.val hs
  have D : discr K = -120 := by
    simpa using discr_eq_of_sq_eq hk (m:= -30) (by simpa using h) sf (by decide)
  obtain ⟨δ,H⟩ := exists_sq_eq_discr hk; rw [D] at H
  let σ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let r : ℂ := Complex.I*(Real.sqrt 120:ℝ)
  have rs : r^2= -120 := by
    dsimp only [r]; rw [mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have B : (σ δ)^2=r^2 := by rw [← map_pow,H,map_intCast,rs]; norm_num
  obtain ⟨γ,G,T⟩ : ∃ γ : K, γ^2=discr K ∧ σ γ=r := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ B with b|b
    · exact ⟨δ,D ▸ H,b⟩
    · exact ⟨-δ,by simpa [D] using H,by simp [b]⟩
  have A := natCard_classGroup_integralClosure_eq_gaussClassNumber (K:=K) (D:=discr K)
    (by omega) σ G (by simpa [r,D] using T) (mem_integralClosure_iff_of_sq_eq_discr hk G)
  rw [classNumber,← Nat.card_eq_fintype_card]; change Nat.card (ClassGroup (integralClosure ℤ K))=4
  rw [A,D]; decide +kernel

private lemma basisEquiv {K : Type*} [Field K] [NumberField K] (hk : finrank ℚ K = 2)
    {s : 𝓞 K} (hs : s ^ 2 = -30) : ∃ e : ZR ≃+* 𝓞 K, e Zsqrtd.sqrtd=s := by
  let t : {x : 𝓞 K // x*x=((-30:ℤ):𝓞 K)} := ⟨s,by simpa [pow_two] using hs⟩
  let f : ZR →+* 𝓞 K := Zsqrtd.lift t
  have inj : Function.Injective f := Zsqrtd.lift_injective t (by intro n; nlinarith [sq_nonneg n])
  have sur : Function.Surjective f := by
    intro x; have H : (s:K)^2= -30 := by exact_mod_cast congrArg Subtype.val hs
    obtain ⟨a,b,B⟩ := (mem_integralClosure_iff_of_sq_eq hk (m:= -30) (by simpa using H) sf
      (by decide) x).mp x.property
    refine ⟨⟨a,b⟩,RingOfIntegers.ext ?_⟩
    change ((a:K)+b*(s:K))=x; simpa using B.symm
  refine ⟨RingEquiv.ofBijective f ⟨inj,sur⟩,?_⟩
  change Zsqrtd.lift t Zsqrtd.sqrtd=s; rw [Zsqrtd.lift_apply_apply]; simp [t]

private lemma sqI {A : Type*} [CommRing A] (s p m a b : A) (h : s * s = p * m)
    (bez : a * p + b * m = 1) : (span ({p,s}:Set A))^2=span {p} := by
  let I := span ({p,s}:Set A)
  have P : p∈I := subset_span (by simp); have S : s∈I := subset_span (by simp)
  apply le_antisymm
  · rw [pow_two,span_pair_mul_span_pair]; apply span_le.mpr; intro z hz
    rcases hz with rfl|rfl|rfl|Z <;> apply mem_span_singleton.mpr
    · exact dvd_mul_right ..
    · exact dvd_mul_right ..
    · exact dvd_mul_left ..
    · obtain rfl := Set.mem_singleton_iff.mp Z; exact ⟨m,h⟩
  · apply (span_singleton_le_iff_mem _).mpr; rw [pow_two]; change p∈I*I
    have V := (I*I).add_mem ((I*I).mul_mem_left a (mul_mem_mul P P))
      ((I*I).mul_mem_left b (mul_mem_mul S S))
    convert V using 1; linear_combination -p*bez-b*h

private lemma pairI {A : Type*} [CommRing A] (s p q a b : A) (h : a * p + b * q = 1) :
    span ({p,s}:Set A)*span ({q,s}:Set A)=span {p*q,s} := by
  let I := span ({p,s}:Set A); let J := span ({q,s}:Set A); let L := span ({p*q,s}:Set A)
  have S : s∈L := subset_span (by simp)
  apply le_antisymm
  · rw [span_pair_mul_span_pair]; apply span_le.mpr; intro x hx; rcases hx with rfl|rfl|rfl|hx
    · exact subset_span (by simp)
    · exact L.mul_mem_left _ S
    · exact L.mul_mem_right _ S
    · obtain rfl := Set.mem_singleton_iff.mp hx; exact L.mul_mem_left _ S
  · apply span_le.mpr; rintro x (rfl|hx)
    · exact mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
    · have xs := Set.mem_singleton_iff.mp hx; subst x
      have X : p*s∈I*J := mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
      have Y : s*q∈I*J := mul_mem_mul (subset_span (by simp)) (subset_span (by simp))
      change s∈I*J
      have eqn : s=a*(p*s)+b*(s*q) := by linear_combination -s*h
      exact eqn.symm ▸ (I*J).add_mem ((I*J).mul_mem_left a X) ((I*J).mul_mem_left b Y)

private lemma four {G : Type*} [CommGroup G] [Fintype G] (n : Fintype.card G = 4) (x y z : G)
    (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1) (xx : x * x = 1) (yy : y * y = 1) (zz : z * z = 1)
    (xyz : x * y * z = 1) : x*y=z ∧ ∀ a : G, a=1 ∨ a=x ∨ a=y ∨ a=z := by
  classical
  have xy : x*y=z := mul_right_cancel (xyz.trans zz.symm)
  have nxy : x≠y := by rintro rfl; exact hz (xy.symm.trans xx)
  have nxz : x≠z := by intro h; exact hy (mul_left_cancel (xy.trans (by simp [h])))
  have nyz : y≠z := by intro h; exact hx (mul_right_cancel (xy.trans (by simp [h])))
  let S : Finset G := {1,x,y,z}
  have C : S.card=4 := Finset.card_eq_four.mpr ⟨1,x,y,z,hx.symm,hy.symm,hz.symm,nxy,nxz,nyz,rfl⟩
  have U := Finset.eq_univ_of_card S (C.trans n.symm)
  exact ⟨xy,fun a ↦ by have H : a∈S := U ▸ Finset.mem_univ a; simpa [S] using H⟩

/-- **The three nonidentity classes of the minus-thirty field are its ramified prime classes.**
For $s^2=-30$ in the quadratic integer ring, put $P_p=(p,s)$ for $p=2,3,5$. Each has
square $(p)$, their product is $(s)$, and their three classes are nontrivial involutions.
Together with the identity they exhaust the class group, and $[P_2][P_3]=[P_5]$.

Source: K. Conrad, [*Class group calculations*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgpex.pdf),
Example 2.4, pp. 2–3. The reduced-form enumeration at discriminant $-120$ is derived here. -/
public theorem minus_thirty_ramified_classes_form_the_klein_four_group {K : Type*} [Field K]
    [NumberField K] (hk : finrank ℚ K = 2) (s : 𝓞 K) (hs : s ^ 2 = -30) :
    let P (p : ℕ) := span ({(p:𝓞 K),s}:Set (𝓞 K))
    ∃ a b c : (Ideal (𝓞 K))⁰, a.val=P 2 ∧ b.val=P 3 ∧ c.val=P 5 ∧
      a.val.IsPrime ∧ b.val.IsPrime ∧ c.val.IsPrime ∧
      a.val^2=span {2} ∧ b.val^2=span {3} ∧ c.val^2=span {5} ∧ a.val*b.val*c.val=span {s} ∧
      classNumber K=4 ∧ let x := ClassGroup.mk0 a; let y := ClassGroup.mk0 b
      let z := ClassGroup.mk0 c
      x≠1 ∧ y≠1 ∧ z≠1 ∧ x*x=1 ∧ y*y=1 ∧ z*z=1 ∧ x*y=z ∧ ∀ w, w=1 ∨ w=x ∨ w=y ∨ w=z := by
  classical
  let P (p : ℕ) := span ({(p:𝓞 K),s}:Set (𝓞 K))
  have nz (p : ℕ) (h : 0<p) : P p ∈ (Ideal (𝓞 K))⁰ := by
    apply mem_nonZeroDivisors_iff_ne_zero.mpr; intro N
    have V : (p:𝓞 K)∈P p := subset_span (by simp)
    rw [N] at V; change (p:𝓞 K)=0 at V; exact (Nat.cast_ne_zero.mpr h.ne') V
  let a : (Ideal (𝓞 K))⁰ := ⟨P 2,nz 2 (by decide)⟩
  let b : (Ideal (𝓞 K))⁰ := ⟨P 3,nz 3 (by decide)⟩
  let c : (Ideal (𝓞 K))⁰ := ⟨P 5,nz 5 (by decide)⟩
  have ss : s*s= -30 := by simpa [pow_two] using hs
  have A : (a.val)^2=span {2} := sqI s 2 (-15) 8 1 (by rw [ss]; norm_num) (by norm_num)
  have B : (b.val)^2=span {3} := sqI s 3 (-10) (-3) (-1) (by rw [ss]; norm_num) (by norm_num)
  have C : (c.val)^2=span {5} := sqI s 5 (-6) (-1) (-1) (by rw [ss]; norm_num) (by norm_num)
  have primeI (p : ℕ) (pr : p.Prime) (I : Ideal (𝓞 K)) (H : I^2=span {(p:𝓞 K)}) : I.IsPrime := by
    have D := congrArg Ideal.absNorm H
    rw [map_pow,absNorm_span_natCast,RingOfIntegers.rank,hk] at D
    apply Ideal.isPrime_of_irreducible_absNorm
    rw [(Nat.pow_left_inj (by decide : 2≠0)).mp D]; exact (Nat.prime_iff.mp pr).irreducible
  have T : a.val*b.val*c.val=span {s} := by
    change span {2,s}*span {3,s}*span {5,s}=_
    rw [pairI s 2 3 (-1) 1 (by norm_num),show (2:𝓞 K)*3=6 by norm_num,
      pairI s 6 5 1 (-1) (by norm_num),show (6:𝓞 K)*5=30 by norm_num]
    apply le_antisymm (span_le.mpr ?_) ((span_singleton_le_iff_mem _).mpr (subset_span (by simp)))
    rintro _ (rfl|Q)
    · exact mem_span_singleton.mpr ⟨-s,by linear_combination hs⟩
    · obtain rfl := Set.mem_singleton_iff.mp Q; exact subset_span (by simp)
  have card := cardinal hk hs
  obtain ⟨e,_⟩ := basisEquiv hk hs
  have non (p : ℕ) (hp : p=2 ∨ p=3 ∨ p=5) (sq : (P p)^2=span {(p:𝓞 K)}) : ¬(P p).IsPrincipal := by
    rintro ⟨v,hv⟩; change P p=span {v} at hv; rw [hv,span_singleton_pow] at sq
    have V := ((span_singleton_eq_span_singleton.mp sq).map e.symm.toMonoidHom)
      |>.map Zsqrtd.normMonoidHom
    let w := e.symm v
    change Associated (Zsqrtd.norm (e.symm (v^2))) (Zsqrtd.norm (e.symm (p:𝓞 K))) at V
    rw [map_pow,map_natCast,pow_two,Zsqrtd.norm_mul] at V
    have H := Int.associated_iff_natAbs.mp V
    have W : (w.norm.natAbs)^2=p^2 := by simpa [w,pow_two,Int.natAbs_mul,Zsqrtd.norm] using H
    have eq : w.norm=(p:ℤ) := by
      have v : w.norm.natAbs=p := by exact (Nat.pow_left_inj (by decide : 2≠0)).mp W
      rw [← Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) w),v]
    change w.re*w.re-(-30)*w.im*w.im=(p:ℤ) at eq
    rcases hp with rfl|rfl|rfl <;> norm_num at eq <;>
      have wi : w.im=0 := by by_contra! h; nlinarith [sq_pos_of_ne_zero h,sq_nonneg w.re]
    all_goals rw [wi] at eq
    all_goals have bound : -2≤w.re ∧ w.re≤2 := by constructor <;> nlinarith
    all_goals obtain ⟨l,h⟩ := bound; generalize w.re=i at eq l h
    all_goals interval_cases i <;> norm_num at eq
  let cl := ClassGroup.mk0 (R:=𝓞 K)
  have ord (u : (Ideal (𝓞 K))⁰) {r : 𝓞 K} (h : u.val^2=span {r}) : cl u*cl u=1 := by
    rw [← map_mul,ClassGroup.mk0_eq_one_iff]; exact ⟨r,by simpa [pow_two] using h⟩
  have pr : cl a*cl b*cl c=1 := by rw [← map_mul,← map_mul,ClassGroup.mk0_eq_one_iff]; exact ⟨s,T⟩
  have na := (ClassGroup.mk0_eq_one_iff a.prop).not.mpr (non 2 (Or.inl rfl) A)
  have nb := (ClassGroup.mk0_eq_one_iff b.prop).not.mpr (non 3 (Or.inr (Or.inl rfl)) B)
  have nc := (ClassGroup.mk0_eq_one_iff c.prop).not.mpr (non 5 (Or.inr (Or.inr rfl)) C)
  have Q := four card (cl a) (cl b) (cl c) na nb nc (ord a A) (ord b B) (ord c C) pr
  exact ⟨a,b,c,rfl,rfl,rfl,primeI 2 (by decide) _ A,primeI 3 (by decide) _ B,
    primeI 5 (by decide) _ C,A,B,C,T,card,na,nb,nc,ord a A,ord b B,ord c C,Q⟩

end MetaMathlibExt
