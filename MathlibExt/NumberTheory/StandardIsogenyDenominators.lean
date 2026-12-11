/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

/-!
# Divisibility between the two coordinate denominators of a short-model point map

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 4, Lemma 4.27.
-/

namespace Polynomial

/-- **The denominator powers in standard isogeny coordinates.**
Let $K$ be a field, $f,u,v,s,t$ polynomials over $K$, and $A,B\in K$. Suppose $u,v$ and
$s,t$ are respectively coprime and the substitution $(x,y)\mapsto(u/v,ys/t)$ from
$y^2=f(x)$ to $Y^2=X^3+AX+B$ satisfies the cleared polynomial identity. Then $v^3\mid t^2$
and $t^2\mid v^3 f$. This is a polynomial assertion, with no smoothness hypothesis needed.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 4](https://math.mit.edu/classes/18.783/2025/LectureNotes4.pdf), Fall 2025, Lemma 4.27, p. 9.
The source states this for an isogeny of elliptic curves in standard form; the version for
arbitrary coprime polynomial data without smoothness is derived here from its proof. -/
public theorem standard_isogeny_denominator_divisibility {K : Type*} [Field K]
    {f u v s t : K[X]} {A B : K} (huv : IsCoprime u v) (hst : IsCoprime s t)
    (he : v ^ 3 * s ^ 2 * f = t ^ 2 * (u ^ 3 + C A * u * v ^ 2 + C B * v ^ 3)) :
    v ^ 3 ∣ t ^ 2 ∧ t ^ 2 ∣ v ^ 3 * f := by
  let W := u^3 + C A*u*v^2 + C B*v^3
  have cop : IsCoprime v W := by
    have hh : W = u^3 + v*(C A*u*v+C B*v^2) := by dsimp [W]; ring
    rw [hh]; exact huv.symm.pow_right.add_mul_left_right _
  change v^3*s^2*f = t^2*W at he
  constructor
  · exact cop.pow_left.dvd_of_dvd_mul_right (he ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · apply hst.symm.pow_left.pow_right.dvd_of_dvd_mul_right (y := v^3*f)
    rw [show v^3*f*s^2 = v^3*s^2*f by ring,he]; exact dvd_mul_right _ _

/-- **The two denominators have the same geometric roots.**
Let $K\to L$ be a field extension, $f,v,t\in K[X]$ with $f$ separable, $v^3\mid t^2$ and
$t^2\mid v^3f$. For every $z\in L$, $v(z)=0$ if and only if $t(z)=0$. Separability is used
on the reverse implication: a new denominator root would be a repeated root of $f$ over $L$.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 4](https://math.mit.edu/classes/18.783/2025/LectureNotes4.pdf), Fall 2025, Lemma 4.27, p. 9.
The source proves this for isogeny denominators over an algebraic closure; the version for
arbitrary polynomials with these divisibilities and any field extension is derived here. -/
public theorem standard_denominator_roots_iff {K L : Type*} [Field K] [Field L] [Algebra K L]
    {f v t : K[X]} (hf : f.Separable) (hv : v ^ 3 ∣ t ^ 2) (ht : t ^ 2 ∣ v ^ 3 * f) (z : L) :
    (v.map (algebraMap K L)).IsRoot z ↔ (t.map (algebraMap K L)).IsRoot z := by
  let g := algebraMap K L
  have h₁ : (v.map g)^3 ∣ (t.map g)^2 := by simpa using map_dvd g hv
  have h₂ : (t.map g)^2 ∣ (v.map g)^3 * f.map g := by simpa using map_dvd g ht
  let P : L[X] := X-C z
  have hp : Irreducible P := irreducible_X_sub_C z
  rw [← dvd_iff_isRoot,← dvd_iff_isRoot]; change P ∣ v.map g ↔ P ∣ t.map g
  constructor
  · intro h; exact hp.prime.dvd_of_dvd_pow ((h.trans (dvd_pow_self _ (by decide : 3 ≠ 0))).trans h₁)
  · intro h; by_contra hnv
    have hcop : IsCoprime P (v.map g) := hp.coprime_iff_not_dvd.mpr hnv
    have hx := (hcop.pow_left (m := 2)).pow_right (n := 3)
    have hd : P^2 ∣ f.map g := hx.dvd_of_dvd_mul_left ((pow_dvd_pow_of_dvd h 2).trans h₂)
    exact hp.not_isUnit (hf.map.squarefree _ (by simpa only [pow_two] using hd))

end Polynomial
