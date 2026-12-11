/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic

/-!
# Integral modular substitutions on complex torus fibers

Changing an integral basis of a lattice preserves its span. Normalizing the second
basis element to one gives the multiplier of the map on quotient tori. This applies to
both determinant signs, so the base parameter is allowed in either half-plane.

## References

* Brian Conrad, Math 248B, *GL₂(ℤ)-action and modular forms*, Proposition 2.1 and
  Example 2.2, p. 2, <https://math.stanford.edu/~conrad/248BPage/handouts/gl2z.pdf>.
-/

namespace MathlibExt.NumberTheory

private noncomputable def period (τ : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ m n : ℤ, z=m*τ+n}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by rintro x y ⟨m,n,rfl⟩ ⟨u,v,rfl⟩; exact ⟨m+u,n+v,by push_cast; ring⟩
  neg_mem' := by rintro x ⟨m,n,rfl⟩; exact ⟨-m,-n,by push_cast; ring⟩

private lemma fiber (τ : ℂ) (hi : τ.im ≠ 0) (a b c d : ℤ) (det : IsUnit (a * d - b * c)) :
    let D := (c:ℂ)*τ+d; let t := ((a:ℂ)*τ+b)/D
    t.im ≠ 0 ∧ ∃ f : (ℂ ⧸ period τ) ≃+ (ℂ ⧸ period t), Continuous f ∧ Continuous f.symm ∧
      ∀ z : ℂ, f (QuotientAddGroup.mk' _ z)=QuotientAddGroup.mk' _ (z/D) := by
  intro D t
  let δ := a*d-b*c
  have δsq : δ*δ=1 := by rcases Int.isUnit_iff.mp det with h|h <;> dsimp [δ] <;> rw [h] <;> norm_num
  have e : (δ:ℂ)*((a:ℂ)*d-b*c)=1 := by exact_mod_cast δsq
  have den : D≠0 := by
    intro h; have im := congrArg Complex.im h; simp [D,Complex.mul_im] at im
    have cz : c=0 := im.resolve_right hi
    have dz : d=0 := by simpa [D,cz] using h
    simp [cz,dz] at det
  have baseIm : t.im ≠ 0 := by
    intro h; have eq : t*D=(a:ℂ)*τ+b := div_mul_cancel₀ _ den
    have eqI := congrArg Complex.im eq; have eqR := congrArg Complex.re eq
    simp only [D,Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.intCast_re,
      Complex.intCast_im,h,zero_mul,add_zero,sub_zero] at eqI eqR
    have A : t.re*(c:ℝ)=a := (mul_right_cancel₀ hi) (by linear_combination eqI)
    have B : t.re*(d:ℝ)=b := by linear_combination eqR-τ.re* A
    have bad : (a:ℝ)*d-b*c=0 := by rw [← A,← B]; ring
    have zz : a*d-b*c=0 := by exact_mod_cast bad
    simp [zz] at det
  let F : ℂ →+ ℂ := AddMonoidHom.mulRight D⁻¹
  let G : ℂ →+ ℂ := AddMonoidHom.mulRight D
  have forward (x : ℂ) (H : x ∈ period τ) : F x ∈ period t := by
    obtain ⟨m,n,rfl⟩ := H; refine ⟨δ*(d*m-c*n),δ*(a*n-b*m),?_⟩
    change ((m:ℂ)*τ+n)*D⁻¹=_; dsimp only [t]; push_cast; field_simp [den]; dsimp only [D]
    linear_combination -((m:ℂ)*τ+n)*e
  have back (x : ℂ) (H : x ∈ period t) : G x ∈ period τ := by
    obtain ⟨m,n,rfl⟩ := H; refine ⟨m*a+n*c,m*b+n*d,?_⟩
    change ((m:ℂ)*t+n)*D=_; dsimp only [t]; push_cast; field_simp [den]; dsimp only [D]; ring
  let φ := QuotientAddGroup.map (period τ) (period t) F (fun x hx ↦ forward x hx)
  let ψ := QuotientAddGroup.map (period t) (period τ) G (fun x hx ↦ back x hx)
  let f : (ℂ ⧸ period τ) ≃+ (ℂ ⧸ period t) :=
    { φ with
      invFun := ψ
      left_inv := fun x ↦ QuotientAddGroup.induction_on x (fun z ↦ by
        change QuotientAddGroup.mk' _ ((z*D⁻¹)*D)=QuotientAddGroup.mk' _ z
        rw [mul_assoc,inv_mul_cancel₀ den,mul_one])
      right_inv := fun x ↦ QuotientAddGroup.induction_on x (fun z ↦ by
        change QuotientAddGroup.mk' _ ((z*D)*D⁻¹)=QuotientAddGroup.mk' _ z
        rw [mul_assoc,mul_inv_cancel₀ den,mul_one]) }
  refine ⟨baseIm,f,?_,?_,fun z ↦ by change QuotientAddGroup.mk' _ (z*D⁻¹)=_; rw [div_eq_mul_inv]⟩
  · apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp (continuous_id.mul_const D⁻¹)
  · apply (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact QuotientAddGroup.continuous_mk.comp (continuous_id.mul_const D)

/-- **A modular substitution acts on the complex torus by its reciprocal denominator.**
Let $\Lambda_t=\mathbb Zt+\mathbb Z$. An integral matrix of determinant $\pm1$ takes
nonreal $\tau$ to $t=(a\tau+b)/(c\tau+d)$ and induces a continuous additive isomorphism
of the quotient tori by $[z]\mapsto[z/(c\tau+d)]$. In particular $-I$ fixes the parameter
and negates the fiber; this is not the identity on the fiber.

Source: Brian Conrad, Math 248B, *GL₂(ℤ)-action and modular forms*, Proposition 2.1 and
Example 2.2, p. 2, <https://math.stanford.edu/~conrad/248BPage/handouts/gl2z.pdf>. -/
public theorem modular_torus_fiber_action :
    ∃ Λ : ℂ → AddSubgroup ℂ, (∀ τ z, z ∈ Λ τ ↔ ∃ m n : ℤ, z=(m:ℂ)*τ+n) ∧
    (∀ (τ : ℂ), τ.im ≠ 0 → ∀ a b c d : ℤ, IsUnit (a * d - b * c) →
      let D := (c:ℂ)*τ+d; let t := ((a:ℂ)*τ+b)/D
      t.im ≠ 0 ∧ ∃ f : (ℂ ⧸ Λ τ) ≃+ (ℂ ⧸ Λ t), Continuous f ∧ Continuous f.symm ∧
        ∀ z : ℂ, f (QuotientAddGroup.mk' _ z) = QuotientAddGroup.mk' _ (z/D)) ∧
    ∀ τ : ℂ, τ.im ≠ 0 → (-(τ:ℂ))/(-1)=τ ∧ ∃ x : ℂ ⧸ Λ τ, -x ≠ x := by
  refine ⟨period,fun _ _ ↦ Iff.rfl,fun τ h a b c d H ↦ fiber τ h a b c d H,?_⟩
  intro τ h; refine ⟨by ring,QuotientAddGroup.mk' _ (1/3:ℂ),?_⟩
  intro he
  have z : (-(1/3:ℂ))-(1/3:ℂ) ∈ period τ :=
    QuotientAddGroup.eq_iff_sub_mem.mp (by simpa using he)
  obtain ⟨m,n,e⟩ := z; have im := congrArg Complex.im e; have re := congrArg Complex.re e
  norm_num [Complex.mul_im,Complex.mul_re] at im re
  have hz := im.resolve_right h
  rw [hz] at re; norm_num at re
  have n1 : (n:ℝ)<0 := by linarith
  have n2 : (-1:ℝ)<n := by linarith
  norm_cast at n1 n2; omega

end MathlibExt.NumberTheory
