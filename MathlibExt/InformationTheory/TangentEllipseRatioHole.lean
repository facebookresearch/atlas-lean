/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **An ellipse tangent at the origin can miss exactly one attainable ratio.**
Consider a positive-definite quadratic error region whose boundary passes through $(0,0)$.
Intersect it with the line of slope $t$, written as $(td,d)$. All lines meet the ellipse at
the origin, but that point supplies no ratio. For every other point on the line the possible
denominators form the chord from zero to an explicit second root. Unless the tangent is the
zero-denominator axis, exactly one finite ratio is absent, even though the closed quadratic
line-intersection test accepts every slope. With a tangent on that axis none is absent.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.8, p. 176 (Gaussian means and covariance matrices).
Proved here: the nonzero-denominator chord and the missing ratio at origin tangency.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem tangent_ellipse_ratio_hole (A B C x y : ℝ) (cp : 0 < C) (det : B ^ 2 < A * C)
    (center : x ≠ 0 ∨ y ≠ 0) :
    let E := fun u v : ℝ => C*(u-x)^2-2*B*(u-x)*(v-y)+A*(v-y)^2
    let H := fun t : ℝ => C*t^2-2*B*t+A
    let a := C*x-B*y; let b := A*y-B*x; let L := fun t : ℝ => a*t+b
    let chord := fun t => 2*L t/H t
    let att := fun t : ℝ => ∃ d : ℝ,d≠0 ∧ E (t*d) d≤E 0 0
    (∀ t d : ℝ,E (t*d) d≤E 0 0 ↔ min 0 (chord t)≤d ∧ d≤max 0 (chord t)) ∧
      (∀ t : ℝ,att t ↔ L t≠0) ∧ (a=0 → ∀ t : ℝ,att t) ∧
      (a≠0 → ∀ t : ℝ,att t ↔ t≠ -b/a) ∧
      ∀ t : ℝ, (∀ d : ℝ,E (t*d) d=E 0 0 ↔ d=0 ∨ d=chord t) := by
  intro E H a b L chord att
  have pos t : 0<H t := by
    dsimp only [H]; apply pos_of_mul_pos_left (b:=C) _ cp.le
    nlinarith only [sq_nonneg (C*t-B),det]
  have form t d : E (t*d) d-E 0 0=H t*d*(d-chord t) := by
    dsimp only [E,chord,L,a,b]; field_simp [(pos t).ne']; dsimp only [H]; ring
  have closed t d : E (t*d) d≤E 0 0 ↔ min 0 (chord t)≤d ∧ d≤max 0 (chord t) := by
    rw [←sub_nonpos,form,mul_assoc,show H t*(d*(d-chord t))≤0 ↔ d*(d-chord t)≤0 by
      simpa only [mul_zero] using (mul_le_mul_iff_right₀ (pos t) : H t*(d*(d-chord t))≤H t*0 ↔ _),
      mul_nonpos_iff]
    by_cases s : 0≤chord t
    · rw [min_eq_left s,max_eq_right s]; constructor
      · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> linarith
      · rintro ⟨l,r⟩; exact Or.inl ⟨l,sub_nonpos.mpr r⟩
    · rw [min_eq_right (le_of_not_ge s),max_eq_left (le_of_not_ge s)]; constructor
      · rintro (⟨l,r⟩|⟨l,r⟩) <;> constructor <;> linarith
      · rintro ⟨l,r⟩; exact Or.inr ⟨r,sub_nonneg.mpr l⟩
  have endpoints t d : E (t*d) d=E 0 0 ↔ d=0 ∨ d=chord t := by
    rw [←sub_eq_zero,form,mul_assoc]; simp [(pos t).ne',sub_eq_zero]
  have yes t : att t ↔ L t≠0 := by
    constructor
    · rintro ⟨d,nz,bound⟩ z; have null : chord t=0 := by dsimp only [chord]; rw [z]; ring
      rw [closed,null,min_self,max_self] at bound; exact nz (le_antisymm bound.2 bound.1)
    · intro nz; refine ⟨chord t,div_ne_zero (mul_ne_zero (by norm_num) nz) (pos t).ne',?_⟩
      exact ((endpoints t _).mpr (Or.inr rfl)).le
  have notBoth (az : a=0) : b≠0 := by
    intro bz; dsimp only [a] at az; dsimp only [b] at bz
    have z : (A*C-B^2)*y=0 := by linear_combination B*az+C*bz
    have yz := (mul_eq_zero.mp z).resolve_left (sub_pos.mpr det).ne'
    rw [yz,mul_zero,sub_zero] at az
    exact center.elim (fun e => e ((mul_eq_zero.mp az).resolve_left cp.ne')) (fun e => e yz)
  refine ⟨closed,yes,?_,?_,endpoints⟩
  · intro az t; rw [yes]; dsimp only [L]; rw [az,zero_mul,zero_add]; exact notBoth az
  · intro nz t; rw [yes]; dsimp only [L]; apply not_congr; rw [eq_div_iff nz]
    constructor <;> intro h <;> linarith only [h]

end InformationTheory
