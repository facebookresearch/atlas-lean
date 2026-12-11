/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic

/-!
# The marked subgroup of order eight in the minus-sixty-five class group

## References

* Keith Conrad, *Class group calculations*, Example 2.6.
-/

open scoped NumberField nonZeroDivisors
namespace NumberField
private abbrev A := Zsqrtd (-65)
private abbrev g : A := ⟨1,1⟩
private abbrev a : A := ⟨4,1⟩
private noncomputable abbrev U : Ideal A := Ideal.span {2,g}
private noncomputable abbrev V : Ideal A := Ideal.span {3,g}
private noncomputable abbrev S {T : Type*} [CommRing T] (x : T) := Ideal.span {x}

private lemma uu : U^2=S (2:A) := by
  rw [sq,U,Ideal.span_pair_mul_span_pair]; apply le_antisymm
  · apply Ideal.span_le.mpr; rintro _ (rfl|rfl|rfl|rfl) <;> apply Ideal.mem_span_singleton.mpr
    · exact dvd_mul_right _ _
    · exact dvd_mul_right _ _
    · exact dvd_mul_left _ _
    · exact ⟨⟨-32,1⟩,by decide⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    let J : Ideal A := Ideal.span {2*2,2*g,g*2,g*g}
    have i : (2:A)*2 ∈ J := Ideal.subset_span (by simp)
    have j : 2*g ∈ J := Ideal.subset_span (by simp)
    have k : g*g ∈ J := Ideal.subset_span (by simp)
    change (2:A) ∈ J
    exact (show (2:A)=g*g-2*g+17*(2*2) by decide) ▸ J.add_mem (J.sub_mem k j) (J.mul_mem_left 17 i)

private lemma vv : V^4=S a := by
  apply le_antisymm
  · rw [show V^4=(V*V)*(V*V) by ring,V,Ideal.span_pair_mul_span_pair,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,j,hj,rfl⟩; rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
      apply Ideal.mem_span_singleton.mpr <;> first
      | exact ⟨⟨4,-1⟩,by decide⟩
      | exact ⟨⟨23,1⟩,by decide⟩
      | exact ⟨⟨-14,8⟩,by decide⟩
      | exact ⟨⟨-178,-2⟩,by decide⟩
      | exact ⟨⟨-16,-60⟩,by decide⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have i := Ideal.pow_mem_pow (I := V) (show (3:A) ∈ V from Ideal.subset_span (by simp)) 4
    have j := Ideal.pow_mem_pow (I := V) (show g ∈ V from Ideal.subset_span (by simp)) 4
    exact (show a=(⟨1184,-79⟩:A)*3^4-25*g^4 by decide) ▸
      (V^4).sub_mem ((V^4).mul_mem_left _ i) ((V^4).mul_mem_left _ j)

private lemma neqN {z b : A} (h : S (z ^ 2) = S b) : z.norm^2=b.norm := by
  have l := Ideal.span_singleton_le_span_singleton.mp h.le
  have r := Ideal.span_singleton_le_span_singleton.mp h.ge
  have normdvd {v w : A} (d : v ∣ w) : v.norm ∣ w.norm := by
    obtain ⟨u,rfl⟩ := d; exact ⟨_,Zsqrtd.norm_mul ..⟩
  have E := Int.dvd_antisymm (Zsqrtd.norm_nonneg (by decide) _) (Zsqrtd.norm_nonneg (by decide) _)
    (normdvd r) (normdvd l)
  simpa only [sq,Zsqrtd.norm_mul] using E

private lemma small {z : A} (h : z.norm ≤ 18) : z.im=0 := by
  have E : z.norm=z.re^2+65*z.im^2 := by rw [Zsqrtd.norm]; ring
  by_contra hz; have b := sq_pos_of_ne_zero hz; nlinarith [sq_nonneg z.re]

private lemma obstacles : ¬ U.IsPrincipal ∧ ¬ (V^2).IsPrincipal ∧ ¬ (U*V^2).IsPrincipal := by
  have one {I : Ideal A} {b : A} (h : I^2=S b) (e : I.IsPrincipal) :
      ∃ z : A, I=S z ∧ z.norm^2=b.norm := by
    obtain ⟨z,hz⟩ := e; change I=S z at hz
    rw [hz,sq,S,Ideal.span_singleton_mul_span_singleton,←sq] at h
    exact ⟨z,hz,neqN h⟩
  have nonsq (z : A) {n : ℤ} (h : z.norm=n) (b : n≤18) (r : n%4=2) : False := by
    have hi := small (h.trans_le b)
    have H : z.re^2=n := by simpa [Zsqrtd.norm,hi,pow_two] using h
    have m := congrArg (· % 4) H
    have k := Int.sq_emod_four z.re
    omega
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · obtain ⟨z,_,n⟩ := one uu e; change z.norm^2=4 at n
    apply nonsq z (n := 2) _ (by decide) (by decide); nlinarith [Zsqrtd.norm_nonneg (by decide) z]
  · obtain ⟨z,hz,n⟩ := one (show (V^2)^2=S a by rw [←pow_mul]; exact vv) e
    change z.norm^2=81 at n; have q : z.norm=9 := by nlinarith [Zsqrtd.norm_nonneg (by decide) z]
    have hi := small (by omega : z.norm≤18)
    have H : z.re^2=9 := by simpa [Zsqrtd.norm,hi,pow_two] using q
    have div : (3:A) ∣ z := by
      have alt : z.re=3 ∨ z.re= -3 :=
        sq_eq_sq_iff_eq_or_eq_neg.mp (by norm_num [H] : z.re^2=(3:ℤ)^2)
      rcases alt with k|k
      · exact ⟨1,by ext <;> simp [hi,k]⟩
      · exact ⟨-1,by ext <;> simp [hi,k]⟩
    have gg : g^2 ∈ V^2 := Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _
    rw [hz] at gg
    have ⟨w,hw⟩ := div.trans (Ideal.mem_span_singleton.mp gg)
    have H := congrArg Zsqrtd.im hw; change 2=3*w.im+0*w.re at H; omega
  · obtain ⟨z,_,n⟩ := one (show (U*V^2)^2=S (2*a) by
      rw [mul_pow,uu,←pow_mul,vv,S,S,Ideal.span_singleton_mul_span_singleton]) e
    change z.norm^2=324 at n
    apply nonsq z (n := 18) _ (by decide) (by decide); nlinarith [Zsqrtd.norm_nonneg (by decide) z]

private lemma marked {T : Type*} [CommRing T] [IsDedekindDomain T] (e : A ≃+* T) :
    let P := U.map e; let Q := V.map e
    ∃ (hP : P ∈ (Ideal T)⁰) (hQ : Q ∈ (Ideal T)⁰),
      let x := ClassGroup.mk0 ⟨P,hP⟩; let y := ClassGroup.mk0 ⟨Q,hQ⟩
      P^2=S (e 2) ∧ Q^4=S (e a) ∧ x^2=1 ∧ y^4=1 ∧
      ∀ i<2, ∀ j<4, x^i*y^j=1 ↔ i=0 ∧ j=0 := by
  intro P Q
  have mapS (b : A) : (S b).map e=S (e b) := by simp [S,Ideal.map_span]
  have p₂ : P^2=S (e 2) := by rw [←mapS,←uu,Ideal.map_pow]
  have q₄ : Q^4=S (e a) := by rw [←mapS,←vv,Ideal.map_pow]
  have pn : P ≠ 0 := by
    intro h; rw [h,zero_pow (by decide)] at p₂
    have H : e 2=0 := Ideal.span_singleton_eq_bot.mp p₂.symm
    exact (by decide : (2:A)≠0) (e.injective (H.trans e.map_zero.symm))
  have qn : Q ≠ 0 := by
    intro h; rw [h,zero_pow (by decide)] at q₄
    have H : e a=0 := Ideal.span_singleton_eq_bot.mp q₄.symm
    exact (by decide : a≠0) (e.injective (H.trans e.map_zero.symm))
  let hp := mem_nonZeroDivisors_of_ne_zero pn; let hq := mem_nonZeroDivisors_of_ne_zero qn
  let X : (Ideal T)⁰ := ⟨P,hp⟩; let Y : (Ideal T)⁰ := ⟨Q,hq⟩
  let x := ClassGroup.mk0 X; let y := ClassGroup.mk0 Y
  have principal (J : Ideal A) : (J.map e).IsPrincipal → J.IsPrincipal := by
    intro h; have H := h.map_ringHom e.symm
    rw [Ideal.map_symm,Ideal.comap_map_of_surjective _ e.surjective] at H
    have eb : (⊥ : Ideal T).comap e = ⊥ := by
      ext z; change e z=0 ↔ z=0; exact map_eq_zero_iff e e.injective
    simpa only [eb,sup_bot_eq] using H
  have clEq (Z : (Ideal T)⁰) : ClassGroup.mk0 Z=1 ↔ Z.val.IsPrincipal :=
    ClassGroup.mk0_eq_one_iff Z.2
  have x2 : x^2=1 := by
    rw [←map_pow]; apply (clEq _).mpr; change (P^2).IsPrincipal; rw [p₂]; exact ⟨_,rfl⟩
  have y4 : y^4=1 := by
    rw [←map_pow]; apply (clEq _).mpr; change (Q^4).IsPrincipal; rw [q₄]; exact ⟨_,rfl⟩
  have xu : x≠1 := fun h => obstacles.1 (principal _ ((clEq X).mp h))
  have y2 : y^2≠1 := by
    intro h; apply obstacles.2.1; apply principal; rw [Ideal.map_pow]
    exact (clEq (Y^2)).mp ((map_pow ..).trans h)
  have neq : x*y^2≠1 := by
    intro h; apply obstacles.2.2; apply principal; rw [Ideal.map_mul,Ideal.map_pow]
    have E := (clEq (X*Y^2)).mp (show ClassGroup.mk0 (X*Y^2)=1 by
      rw [map_mul,map_pow]; exact h)
    exact (show (P * Q^2).IsPrincipal from E)
  refine ⟨hp,hq,p₂,q₄,x2,y4,?_⟩
  intro i bi j bj; change x^i*y^j=1 ↔ _
  have y1 : y≠1 := fun h => y2 (by rw [h,one_pow])
  have xy (h : x*y=1) : False := y2 (by
    have e := congrArg (·^2) h; simpa only [mul_pow,x2,one_mul,one_pow] using e)
  have y3 (h : y^3=1) : False := y1 (by calc y = y^3*y := by rw [h,one_mul]
                                               _ = 1 := by rwa [←pow_succ])
  have xy3 (h : x*y^3=1) : False := y2 (by
    have E := congrArg (·^2) h; rw [mul_pow,x2,one_mul,←pow_mul] at E
    simpa only [show 3*2=4+2 by decide,pow_add,y4,one_mul,one_pow] using E)
  interval_cases i <;> interval_cases j <;> simp_all

/-- **Two marked ideal classes of orders two and four in the minus-sixty-five field.**
For the ramified ideal $P=(2,1+\sqrt{-65})$ and split prime $Q=(3,1+\sqrt{-65})$,
$P^2=(2)$ and $Q^4=(4+\sqrt{-65})$. Their classes have respective orders two and four
and no nontrivial relation with exponents in the indicated ranges. This identifies
their subgroup without asserting that they exhaust the class group.

Source: Keith Conrad, [*Class group calculations*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/classgpex.pdf), Example 2.6, p. 5. -/
public theorem minus_sixty_five_marked_class_subgroup {K : Type*} [Field K] [NumberField K]
    (dim : Module.finrank ℚ K = 2) (w : 𝓞 K) (hw : w ^ 2 = -65) :
    let P : Ideal (𝓞 K) := Ideal.span {2,1+w}; let Q : Ideal (𝓞 K) := Ideal.span {3,1+w}
    ∃ (hP : P ∈ (Ideal (𝓞 K))⁰) (hQ : Q ∈ (Ideal (𝓞 K))⁰),
      let x := ClassGroup.mk0 ⟨P,hP⟩; let y := ClassGroup.mk0 ⟨Q,hQ⟩
      P^2=Ideal.span {2} ∧ Q^4=Ideal.span {4+w} ∧ x^2=1 ∧ y^4=1 ∧
      ∀ i<2, ∀ j<4, x^i*y^j=1 ↔ i=0 ∧ j=0 := by
  let r : {y : 𝓞 K // y*y=((-65:ℤ):𝓞 K)} := ⟨w,by simpa [sq] using hw⟩
  let φ := Zsqrtd.lift r
  have inj := Zsqrtd.lift_injective r (fun n h => by nlinarith [sq_nonneg n])
  have hK : (w:K)^2=((-65:ℤ):K) := by
    have H := congrArg (algebraMap (𝓞 K) K) hw
    norm_num only [map_pow,map_neg,map_ofNat,Int.cast_neg,Int.cast_ofNat] at H ⊢; exact H
  have sur : Function.Surjective φ := by
    intro z
    have H := (mem_integralClosure_iff_of_sq_eq dim hK
      (Int.squarefree_natAbs.mp (by decide +kernel)) (by decide) z.val).mp z.2
    obtain ⟨i,j,h⟩ := H; refine ⟨⟨i,j⟩,Subtype.ext ?_⟩
    change (algebraMap (𝓞 K) K) ((i:𝓞 K)+(j:𝓞 K)*w)=z.val
    rw [map_add,map_mul,map_intCast,map_intCast]
    simpa only [show (-65:ℤ)%4≠1 by decide,ite_false] using h.symm
  let e := RingEquiv.ofBijective φ ⟨inj,sur⟩
  have eg : e g=1+w := by change ((1:ℤ):𝓞 K)+((1:ℤ):𝓞 K)*w=1+w; simp
  have ea : e a=4+w := by change ((4:ℤ):𝓞 K)+((1:ℤ):𝓞 K)*w=4+w; simp
  have H := marked e
  simpa only [U,V,Ideal.map_span,Set.image_insert_eq,Set.image_singleton,eg,ea,map_ofNat,S] using H

end NumberField
