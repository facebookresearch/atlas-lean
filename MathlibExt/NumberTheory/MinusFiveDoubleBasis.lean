/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Two copies of the ramified prime above two in the minus-five quadratic ring

## References

* Keith Conrad, *Ideal classes and relative integers*, Example 9.
-/

namespace Zsqrtd
private abbrev A := Zsqrtd (-5)
private abbrev g : A := ⟨1,1⟩
private abbrev h : A := ⟨1,-1⟩
private abbrev P : Ideal A := Ideal.span {2,g}

private lemma nonprincipal_P : ¬P.IsPrincipal := by
  intro ⟨z,hz⟩
  change P = Ideal.span {z} at hz
  let v : A →+* ZMod 2 := lift ⟨1,by decide⟩
  have le : P ≤ RingHom.ker v := by
    rw [P,Ideal.span_le]; rintro _ (rfl|rfl) <;> change v _=0 <;> decide
  have two : z ∣ 2 := Ideal.mem_span_singleton.mp (by rw [←hz]; exact Ideal.subset_span (by simp))
  have w : z ∣ g := Ideal.mem_span_singleton.mp (by rw [←hz]; exact Ideal.subset_span (by simp))
  have d₁ : z.norm ∣ 4 := by
    obtain ⟨k,e⟩ := two; exact ⟨k.norm,by rw [show (4:ℤ)=(2:A).norm by decide, e,norm_mul]⟩
  have d₂ : z.norm ∣ 6 := by
    obtain ⟨k,e⟩ := w; exact ⟨k.norm,by rw [show (6:ℤ)=g.norm by decide,e,norm_mul]⟩
  have d : z.norm ∣ 2 := dvd_sub d₂ d₁
  have pos : 0<z.norm := lt_of_le_of_ne (norm_nonneg (by decide) z) (by
    rintro e; rw [←e] at d; norm_num at d)
  have bd := Int.le_of_dvd (by decide : (0:ℤ)<2) d
  have one : z.norm=1 := by
    have E : z.norm=z.re^2+5*z.im^2 := by rw [norm]; ring
    have im : z.im=0 := by
      by_contra H; have hi : 1 ≤ z.im^2 := by have := sq_pos_of_ne_zero H; omega
      nlinarith [sq_nonneg z.re]
    rw [im] at E
    have no : z.re^2 ≠ 2 := by
      intro eqn; have H := congrArg (Int.castRingHom (ZMod 4)) eqn
      have bad : ∀ k : ZMod 4, k^2≠2 := by decide
      exact bad _ (by simpa using H)
    omega
  have un := (norm_eq_one_iff' (by decide) z).mp one
  have ht : P=⊤ := hz.trans (Ideal.span_singleton_eq_top.mpr un)
  have bad : (1:A) ∈ RingHom.ker v := le (ht ▸ Submodule.mem_top)
  simp at bad

-- Background, not proved here: `P` is the prime of `A` above `2`, which ramifies, `P^2=(2)`.
-- The two columns have determinant `8-gh=2`.
/-- **Two copies of a nonprincipal ideal over two have an explicit basis.**
In $A=\mathbb Z[\sqrt{-5}]$ put $g=1+\sqrt{-5}$ and $h=1-\sqrt{-5}$, and let $P=(2,g)$.
Then $P$ is not principal, and there is an $A$-linear equivalence $e:A\times A\to P\times P$
with $e(x,y)=(2x+gy,\ hx+4y)$ for all $x,y\in A$; so $P\times P$ is free with basis
$e(1,0)=(2,h)$ and $e(0,1)=(g,4)$.

Source: Keith Conrad, [*Ideal classes and relative integers*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/relativeintandidealclasses.pdf), Example 9, pp. 3–4, states the nonprincipality of $P$ and freeness of its double. The explicit basis is derived here. -/
public theorem minus_five_ramified_ideal_double_basis :
    let A := Zsqrtd (-5); let g : A := ⟨1,1⟩; let h : A := ⟨1,-1⟩
    let P : Ideal A := Ideal.span {2,g}
    ¬P.IsPrincipal ∧ ∃ e : (A × A) ≃ₗ[A] (P × P), ∀ x y,
      (e (x,y)).1.val=2*x+g*y ∧ (e (x,y)).2.val=h*x+4*y := by
  refine ⟨nonprincipal_P,?_⟩
  have m2 : (2:A) ∈ P := Ideal.subset_span (by simp)
  have mg : g ∈ P := Ideal.subset_span (by simp)
  have mh : h ∈ P := (show h=2-g by decide) ▸ P.sub_mem m2 mg
  have m4 : (4:A) ∈ P := (show (4:A)=2+2 by decide) ▸ P.add_mem m2 m2
  let L : A × A →ₗ[A] P × P := {
    toFun z := (⟨2*z.1+g*z.2,P.add_mem (P.mul_mem_right _ m2) (P.mul_mem_right _ mg)⟩,
      ⟨h*z.1+4*z.2,P.add_mem (P.mul_mem_right _ mh) (P.mul_mem_right _ m4)⟩)
    map_add' := by rintro ⟨a,b⟩ ⟨c,d⟩; apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring
    map_smul' := by rintro r ⟨a,b⟩; apply Prod.ext <;> apply Subtype.ext <;> dsimp <;> ring }
  have gh : g*h=6 := by decide
  have addRel : g+h=2 := by decide
  have gg : g*g=2*(g-3) := by decide
  have inj : Function.Injective L := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have e₁ := congrArg (fun t : P × P => t.1.val) e
    have e₂ := congrArg (fun t : P × P => t.2.val) e
    change 2*a+g*b=2*c+g*d at e₁; change h*a+4*b=h*c+4*d at e₂
    have H₁ : 2*(a-c)=0 := by linear_combination 4*e₁-g*e₂+(a-c)*gh
    have H₂ : 2*(b-d)=0 := by linear_combination 2*e₂-h*e₁+(b-d)*gh
    have cancel (z : A) (hz : 2*z=0) : z=0 := by
      apply Zsqrtd.ext
      · have H := congrArg Zsqrtd.re hz; change 2*z.re+(-5)*0*z.im=0 at H; change z.re=0; omega
      · have H := congrArg Zsqrtd.im hz; change 2*z.im+0*z.re=0 at H; change z.im=0; omega
    exact Prod.ext (sub_eq_zero.mp (cancel _ H₁)) (sub_eq_zero.mp (cancel _ H₂))
  have sur : Function.Surjective L := by
    rintro ⟨x,y⟩
    obtain ⟨a,b,hx⟩ := Ideal.mem_span_pair.mp x.2; obtain ⟨c,d,hy⟩ := Ideal.mem_span_pair.mp y.2
    refine ⟨(2*x.val-g*c-(g-3)*d,y.val-h*a-3*b),?_⟩
    apply Prod.ext <;> apply Subtype.ext
    · change 2*(2*x.val-g*c-(g-3)*d)+g*(y.val-h*a-3*b)=x.val
      rw [←hx,←hy]; linear_combination -a*gh+d*gg
    · change h*(2*x.val-g*c-(g-3)*d)+4*(y.val-h*a-3*b)=y.val
      rw [←hx,←hy]; linear_combination (2*b-c-d)*gh + (3*d)*addRel
  exact ⟨LinearEquiv.ofBijective L ⟨inj,sur⟩,fun _ _ => ⟨rfl,rfl⟩⟩

end Zsqrtd
