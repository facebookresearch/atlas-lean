/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.Tactic

/-!
# The two blowups at the point at infinity of a plane quartic double cover

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV, Remark 8.4.
-/

namespace Polynomial
open Ideal

private lemma sat {K : Type*} [Field K] (S : K[X][X]) (hs : eval 0 S ≠ 0) (g : K[X][X]) :
    (∃ n : ℕ, X ^ n * g ∈ span {X ^ 2 * S}) ↔ g ∈ span {S} := by
  have h : ¬(X : K[X][X]) ∣ S := fun dv => hs (by
    obtain ⟨h,rfl⟩ := dv; simp)
  have rel := (prime_X (R := K[X])).irreducible.isRelPrime_iff_not_dvd.mpr h
  constructor
  · rintro ⟨n,e⟩; rw [mem_span_singleton] at e ⊢
    exact (rel.symm.pow_right (n := n)).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans e)
  · intro e; use 2; rw [mem_span_singleton] at e ⊢; exact mul_dvd_mul_left _ e

/-- **Two blowups separate the branches at infinity of a quartic double cover.**
On the chart where the projective ordinate is one, write $z=xv$ and then $v=xw$.
The other charts add no new points above the singularity. The exceptional intersection
has coordinate algebra $k[w]/(w^2-a)$, where $a$ is the nonzero leading coefficient.
Over a field $k$ of characteristic different from 2, the exceptional polynomial has simple roots,
and the fibre has a $k$-point exactly when $a$ is a square in $k$.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV, Remark 8.4, p. 145 and pp. 146–147. The chart equations, saturation and
residue algebra are derived here; only the behavior at infinity is asserted. -/
public theorem quartic_double_cover_two_blowups_at_infinity {K : Type*} [Field K]
    [NeZero (2 : K)] (a b c d e : K) (ha : a ≠ 0) :
    let R := K[X][X]
    let x : R := X; let v : R := C X
    let h := fun t : R => C (C a)+C (C b)*t+C (C c)*t^2+C (C d)*t^3+C (C e)*t^4
    let P := fun (u z : R) => z^2-(C (C a)*u^4+C (C b)*u^3*z+C (C c)*u^2*z^2+
      C (C d)*u*z^3+C (C e)*z^4)
    let S := v^2-x^2*h v; let T := v^2-h (x*v)
    let W := (X^2-C a : K[X])
    P x (x*v) = x^2*S ∧
      (∀ g : R, (∃ n : ℕ, x^n*g ∈ span {P x (x*v)}) ↔ g ∈ span {S}) ∧
      (x*v)^2-x^2*h (x*v) = x^2*T ∧
      (∀ g : R, (∃ n : ℕ, x^n*g ∈ span {(x*v)^2-x^2*h (x*v)}) ↔ g ∈ span {T}) ∧
      (span {T}).map (evalRingHom (0:K[X])) = span {W} ∧
      (∀ r : K, eval r W = 0 → eval r W.derivative ≠ 0) ∧
      (∀ z : K, eval z (eval 0 S) = 0 ↔ z=0) ∧
      (∃ U : R, P (x*v) x=x^2*U ∧ eval 0 U=1) ∧
      (x^2-(x*v)^2*h x=x^2*(1-v^2*h x)) ∧
      (∀ r : K, eval r (eval 0 (1-v^2*h x))=0 ↔ r≠0 ∧ (r⁻¹)^2=a) ∧
      (Nonempty (AdjoinRoot W →ₐ[K] K) ↔ IsSquare a) := by
  classical
  intro R x v h P S T W
  dsimp only [R] at x v h P S T ⊢
  have first : P x (x*v)=x^2*S := by dsimp [P,S,h]; ring
  have second : (x*v)^2-x^2*h (x*v)=x^2*T := by dsimp [T]; ring
  let ev := evalRingHom (0:K[X])
  have ex : ev x=0 := eval_X
  have cv : ev v=X := eval_C
  have kC (z : K) : ev (C (C z))=C z := eval_C
  have eh (u : R) : ev (h u) = C a+C b*ev u+C c*(ev u)^2+C d*(ev u)^3+C e*(ev u)^4 := by
    simp only [h,map_add,map_mul,map_pow,kC]
  have es : eval 0 S=(X:K[X])^2 := by
    change ev S=_; simp only [S,map_sub,map_pow,map_mul,cv,ex]; ring
  have et : eval 0 T=W := by change ev T=_; simp only [T,map_sub,map_pow,cv,eh,map_mul,ex]; simp [W]
  have wn : W≠0 := X_pow_sub_C_ne_zero (by decide : 0<2) a
  refine ⟨first,fun g => by rw [first]; exact sat _ (es.trans_ne (pow_ne_zero _ X_ne_zero)) _,
    second,fun g => by rw [second]; exact sat _ (et.trans_ne wn) _,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [map_span,Set.image_singleton]; change span {eval 0 T}=span {W}; rw [et]
  · intro r hr; have hr' : r^2=a := by simpa [W,sub_eq_zero] using hr
    have nz : r≠0 := by rintro rfl; simp [ha.symm] at hr'
    simp [W,derivative_pow,nz,NeZero.ne (2:K)]
  · intro z; simp [es]
  · refine ⟨1-x^2*(C (C a)*v^4+C (C b)*v^3+C (C c)*v^2+C (C d)*v+C (C e)),?_,?_⟩
    · dsimp [P]; ring
    · change (evalRingHom (0:K[X])) _=1; simp [x]
  · ring
  · intro r; change eval r (ev (1-v^2*h x))=0 ↔ _
    have u : ev (h x)=C a := by rw [eh,ex]; simp
    simp only [map_sub,map_one,map_mul,map_pow,cv,u,eval_sub,eval_mul,eval_pow,eval_X,
      eval_C,eval_one,sub_eq_zero]
    constructor
    · intro hr; have nr : r≠0 := by rintro rfl; simp at hr
      exact ⟨nr,by field_simp; linear_combination hr⟩
    · rintro ⟨hr,e⟩; field_simp at e; linear_combination e
  · constructor
    · rintro ⟨φ⟩; refine ⟨φ (AdjoinRoot.root W),?_⟩
      have rootSq : AdjoinRoot.root W ^ 2 = AdjoinRoot.of W a := by
        apply sub_eq_zero.mp
        simpa only [W,eval₂_sub,eval₂_X_pow,eval₂_C] using AdjoinRoot.eval₂_root W
      rw [←pow_two,←map_pow,rootSq]; exact (φ.commutes a).symm
    · rintro ⟨r,h⟩; exact ⟨AdjoinRoot.liftAlgHom W (Algebra.ofId K K) r (by
        simp [W,eval₂_sub,pow_two,h])⟩

/-- **No rational branch lies over infinity for the quartic with leading coefficient $-2p$.**
For a positive rational $p$, the algebra $\mathbb Q[w]/(w^2+2p)$ has no rational point. It is the
residue algebra at infinity of a double cover $z^2=h(x)$ whose quartic $h$ has leading coefficient
$-2p$, so the rational point at infinity of the singular plane model does not lift to the resolved
fiber.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV, pp. 146–147. The residue-algebra proof only needs positivity of $p$. -/
public theorem negative_quartic_infinity_no_rational_branch (p : ℚ) (hp : 0 < p) :
    IsEmpty (AdjoinRoot (X^2-C (-2*p)) →ₐ[ℚ] ℚ) := by
  constructor; intro φ
  let W := (X^2-C (-2*p) : ℚ[X])
  have eq : (AdjoinRoot.root W)^2=AdjoinRoot.of W (-2*p) := sub_eq_zero.mp (by
    simpa only [W,eval₂_sub,eval₂_X_pow,eval₂_C] using AdjoinRoot.eval₂_root W)
  have h := congrArg φ eq
  rw [map_pow,show φ (AdjoinRoot.of W (-2*p))= -2*p from φ.commutes _] at h
  nlinarith [sq_nonneg (φ (AdjoinRoot.root W))]

end Polynomial
