/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic

/-!
# Products of two quadratic norms in a biquadratic extension

## References

* J. S. Milne, *Class Field Theory*, v4.03, VIII Lemma 3.8.
-/

namespace QuadraticAlgebra
private abbrev Q {k : Type*} [CommRing k] (a : k) := QuadraticAlgebra k a 0
private lemma nrm {k : Type*} [Field k] {a : k} (x y : k) :
    Algebra.norm k (⟨x,y⟩ : Q a) = x^2-a*y^2 := by
  rw [Algebra.norm_apply]; change (DistribSMul.toLinearMap k (Q a) (⟨x,y⟩ : Q a)).det = _
  rw [det_toLinearMap_eq_norm,norm_def]; dsimp; ring

/-- **Products of quadratic norms as relative norms from a biquadratic field.**
Let $k$ have characteristic different from two, and suppose $a,b,ab$ are nonsquares in $k$.
Put $D=k(\sqrt{ab})$ and $L=D(\sqrt a)=k(\sqrt a,\sqrt b)$. For nonzero $c\in k$, its
image in $D$ is a norm from $L/D$ exactly when $c$ is a product of norms from $k(\sqrt a)$
and $k(\sqrt b)$ down to $k$.

Source: J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03, VIII, Lemma 3.8, pp. 236–237. This is the genuine biquadratic case. The coordinate proof used here is derived here. -/
public theorem biquadratic_relative_norm_product_criterion {k : Type*} [Field k] [NeZero (2 : k)]
    (a b : k) [ha : Fact (¬ IsSquare a)] [hb : Fact (¬ IsSquare b)] [Fact (¬ IsSquare (a*b))]
    (c : kˣ) :
    let D := QuadraticAlgebra k (a*b) 0
    let L := QuadraticAlgebra D (algebraMap k D a) 0
    IsField L ∧ ((∃ x : QuadraticAlgebra k a 0, ∃ y : QuadraticAlgebra k b 0,
      Algebra.norm k x * Algebra.norm k y = c) ↔
      ∃ z : L, Algebra.norm D z = algebraMap k D (c:k)) := by
  intro D L
  have an : a ≠ 0 := fun e => ha.out (e ▸ IsSquare.zero)
  have h2 : (2:k) ≠ 0 := NeZero.ne _
  have ns : ¬IsSquare (algebraMap k D a) := by
    rintro ⟨⟨u,v⟩,h⟩; have hR := congrArg re h; have hI := congrArg im h
    change a = u*u+a*b*v*v at hR
    change 0 = u*v+v*u+0*v*v at hI
    have h0 : 2*u*v=0 := by linear_combination -hI
    rcases mul_eq_zero.mp h0 with hu|hv
    · obtain rfl := (mul_eq_zero.mp hu).resolve_left h2
      have H : b*v^2=1 := by apply mul_left_cancel₀ an; linear_combination -hR
      have vn : v≠0 := by rintro e; simp [e] at H
      exact hb.out ⟨v⁻¹,by field_simp; linear_combination H⟩
    · subst v; exact ha.out ⟨u,by simpa using hR⟩
  let : Fact (¬IsSquare (algebraMap k D a)) := ⟨ns⟩
  refine ⟨Field.toIsField L,?_⟩
  have eqn (r t s h : k) :
      Algebra.norm D (⟨⟨r,t⟩,⟨s,h⟩⟩ : L) = algebraMap k D (c:k) ↔
        r^2+a*b*t^2-a*(s^2+a*b*h^2)=(c:k) ∧ r*t=a*s*h := by
    rw [nrm]; change (_ : Q (a*b)) = ⟨(c:k),0⟩ ↔ _
    rw [QuadraticAlgebra.ext_iff]
    simp only [sq, mk_mul_mk, zero_mul, add_zero, re_sub, re_mul,
      algebraMap_re, algebraMap_im, mul_zero, im_sub, im_mul, D]; constructor
    · rintro ⟨hr,hi⟩; constructor
      · linear_combination hr
      · apply mul_left_cancel₀ h2; linear_combination hi
    · rintro ⟨hr,hi⟩; constructor
      · linear_combination hr
      · linear_combination 2*hi
  constructor
  · rintro ⟨⟨u,v⟩,⟨m,n⟩,hn⟩; rw [nrm,nrm] at hn
    refine ⟨⟨⟨u*m,v*n⟩,⟨v*m,u*n/a⟩⟩,(eqn ..).mpr ⟨?_,?_⟩⟩
    · field_simp [an]; linear_combination hn
    · field_simp
  · rintro ⟨⟨⟨r,t⟩,⟨s,h⟩⟩,hz⟩; obtain ⟨hr,hi⟩ := (eqn ..).mp hz
    by_cases rn : r=0
    · subst r; rw [zero_mul,eq_comm,mul_eq_zero] at hi
      rcases hi with e|e
      · obtain rfl := (mul_eq_zero.mp e).resolve_left an
        refine ⟨⟨a*h,t⟩,⟨0,1⟩,?_⟩; rw [nrm,nrm]; linear_combination hr
      · subst h; refine ⟨⟨0,1⟩,⟨s,t⟩,?_⟩; rw [nrm,nrm]; linear_combination hr
    · refine ⟨⟨r,s⟩,⟨1,a*h/r⟩,?_⟩; rw [nrm,nrm]; field_simp
      linear_combination r^2*hr - a*b*(r*t+a*s*h)*hi

end QuadraticAlgebra
