/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TwistedEdwards
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Edwards points and a Weierstrass cubic

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 2, §2.4.
-/

namespace TwistedEdwardsCurve
variable {K : Type*} [Field K] [NeZero (2 : K)]

omit [NeZero (2 : K)] in
private lemma squareOne : IsSquare (1 : K) := ⟨1, by simp⟩
private lemma negOneNeOne : (-1 : K) ≠ 1 := by have := NeZero.ne (2 : K); grind

private abbrev ed (d : K) := {v : K × K // v.1^2+v.2^2 = 1+d*v.1^2*v.2^2}
private abbrev cu (d : K) := {v : K × K // v.2^2 = (v.1-d-1)*(v.1^2-4*d)}
private def X (d y : K) := 2*(1-d*y)/(1-y)
private def Y (d x y : K) := 2*(d+1-X d y)/x
private def xx (d u v : K) := 2*(d+1-u)/v
private def yy (d u : K) := (u-2)/(u-2*d)

private lemma good {d x y : K} (hd : ¬ IsSquare d) (h : x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hx : x ≠ 0) : 1-y ≠ 0 ∧ Y d x y ≠ 0 ∧
    Y d x y ^ 2 = (X d y-d-1)*(X d y^2-4*d) := by
  have h1 : d ≠ 1 := fun he => hd (he ▸ squareOne)
  have h₂ := NeZero.ne (2 : K)
  have hy : 1-y ≠ 0 := by grind
  have hY : Y d x y ≠ 0 := by dsimp [Y,X]; field_simp [hx,hy]; grind
  refine ⟨hy,hY,?_⟩
  dsimp [Y,X]; field_simp [hx,hy]; grind

private lemma back {d u v : K} (hd : ¬ IsSquare d) (h : v ^ 2 = (u - d - 1) * (u ^ 2 - 4 * d))
    (hv : v ≠ 0) : u-2*d ≠ 0 ∧ xx d u v ≠ 0 ∧ 1-yy d u ≠ 0 ∧
    xx d u v ^ 2 + yy d u ^ 2 = 1+d*xx d u v ^ 2*yy d u ^ 2 := by
  have h1 : d ≠ 1 := fun he => hd (he ▸ squareOne)
  have h₂ := NeZero.ne (2 : K)
  have hu : u-2*d ≠ 0 := by
    intro he; apply hd; use v/(2*(d-1)); field_simp [h₂,sub_ne_zero.mpr h1]; grind
  have hx : xx d u v ≠ 0 := by dsimp [xx]; field_simp [hv]; grind
  have hy : 1-yy d u ≠ 0 := by dsimp [yy]; field_simp [hu]; grind
  refine ⟨hu,hx,hy,?_⟩; dsimp [xx,yy]; field_simp [hv,hu]; grind

private noncomputable def fwd {d : K} (hd : ¬ IsSquare d) (p : ed d) : Option (cu d) := by
  classical
  obtain ⟨⟨x,y⟩,h⟩ := p
  exact if hx : x = 0 then (if y = 1 then none else some ⟨(d+1,0), by dsimp; ring⟩)
    else some ⟨(X d y, Y d x y), (good hd h hx).2.2⟩

open scoped Classical in
private noncomputable def bwd {d : K} (hd : ¬ IsSquare d) : Option (cu d) → ed d
  | none => ⟨(0,1), by simp⟩
  | some ⟨⟨u,v⟩,h⟩ => if hv : v = 0 then ⟨(0,-1), by simp⟩ else
      ⟨(xx d u v, yy d u), (back hd h hv).2.2.2⟩

/-- **Edwards points and Weierstrass points.**
Let $K$ be a field of characteristic different from two and let $d\in K$ be nonsquare. This is
a bijection from the solutions $(x,y)\in K^2$ to $x^2+y^2=1+dx^2y^2$ onto the solutions
$(u,v)\in K^2$ to $v^2=(u-d-1)(u^2-4d)$ together with one point at infinity (`none`). Its values
are given by `edwards_weierstrass_equiv_zero_one`, `edwards_weierstrass_equiv_zero_neg_one` and
`edwards_weierstrass_equiv_of_ne_zero`.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 2](https://math.mit.edu/classes/18.783/2025/LectureNotes2.pdf), Fall 2025, §2.4, pp. 5–6. The inverse coordinates on the nonexceptional chart are derived here. -/
public noncomputable def edwards_weierstrass_equiv (d : K) (hd : ¬ IsSquare d) :
    {p : K × K // p.1 ^ 2 + p.2 ^ 2 = 1 + d * p.1 ^ 2 * p.2 ^ 2} ≃
    Option {p : K × K // p.2 ^ 2 = (p.1 - d - 1) * (p.1 ^ 2 - 4 * d)} where
  toFun := fwd hd
  invFun := bwd hd
  left_inv := by
    rintro ⟨⟨x,y⟩,h⟩; change x^2+y^2=1+d*x^2*y^2 at h
    by_cases hx : x = 0
    · subst x; have H : y = 1 ∨ y = -1 := by grind
      rcases H with rfl | rfl <;> apply Subtype.ext <;> simp [fwd,bwd,negOneNeOne]
    · obtain ⟨hy,hv,hcurve⟩ := good hd h hx
      have hu := (back hd hcurve hv).1
      have eX : X d y * (1-y) = 2*(1-d*y) := div_mul_cancel₀ _ hy
      have eY : Y d x y * x = 2*(d+1-X d y) := div_mul_cancel₀ _ hx
      apply Subtype.ext
      simp only [fwd, dite_eq_right hx, bwd, dite_eq_right hv]
      apply Prod.ext
      · exact (div_eq_iff hv).mpr (by linear_combination -eY)
      · exact (div_eq_iff hu).mpr (by linear_combination eX)
  right_inv := by
    rintro (_ | ⟨⟨u,v⟩,h⟩)
    · simp [bwd,fwd]
    · change v^2=(u-d-1)*(u^2-4*d) at h
      have h₂ := NeZero.ne (2 : K)
      by_cases hv : v = 0
      · subst v
        have hu : u = d+1 := by
          by_contra hh; have he : u^2 = 4*d := by grind
          exact hd ⟨u/2, by field_simp [h₂]; grind⟩
        subst u; simp [bwd,fwd,negOneNeOne]
      · obtain ⟨hu,hx,hy,-⟩ := back hd h hv
        have ey : yy d u * (u-2*d) = u-2 := div_mul_cancel₀ _ hu
        have ex : xx d u v * v = 2*(d+1-u) := div_mul_cancel₀ _ hv
        have ee : X d (yy d u) = u := (div_eq_iff hy).mpr (by linear_combination ey)
        have hback : bwd hd (some ⟨(u,v),h⟩) = ⟨(xx d u v,yy d u),(back hd h hv).2.2.2⟩ := by
          simp only [bwd, dite_eq_right hv]
        rw [hback]; simp only [fwd, dite_eq_right hx, Option.some.injEq]
        apply Subtype.ext; apply Prod.ext
        · exact ee
        · change 2*(d+1-X d (yy d u))/(xx d u v) = v
          rw [ee,div_eq_iff hx]; linear_combination -ex

/-- The bijection `edwards_weierstrass_equiv` sends the point $(0,1)$ to the point at infinity
(`none`), for every field $K$ of characteristic different from two and every nonsquare $d\in K$. -/
public theorem edwards_weierstrass_equiv_zero_one (d : K) (hd : ¬ IsSquare d) :
    edwards_weierstrass_equiv d hd ⟨(0, 1), by simp⟩ = none := by
  simp [edwards_weierstrass_equiv, fwd]

/-- The bijection `edwards_weierstrass_equiv` sends the point $(0,-1)$ to the point $(d+1,0)$, for
every field $K$ of characteristic different from two and every nonsquare $d\in K$. -/
public theorem edwards_weierstrass_equiv_zero_neg_one (d : K) (hd : ¬ IsSquare d) :
    edwards_weierstrass_equiv d hd ⟨(0, -1), by simp⟩ = some ⟨(d + 1, 0), by ring⟩ := by
  simp [edwards_weierstrass_equiv, fwd, negOneNeOne]

/-- Let $K$ be a field of characteristic different from two and let $d\in K$ be nonsquare. The
bijection `edwards_weierstrass_equiv` sends every solution $(x,y)$ of $x^2+y^2=1+dx^2y^2$ with
$x\neq0$ to the affine point $(u,v)$ with $u=2(1-dy)/(1-y)$ and $v=2(d+1-u)/x$. -/
public theorem edwards_weierstrass_equiv_of_ne_zero (d : K) (hd : ¬ IsSquare d)
    (p : {p : K × K // p.1 ^ 2 + p.2 ^ 2 = 1 + d * p.1 ^ 2 * p.2 ^ 2}) (hx : p.1.1 ≠ 0) :
    (edwards_weierstrass_equiv d hd p).map Subtype.val =
      some (2 * (1 - d * p.1.2) / (1 - p.1.2),
        2 * (d + 1 - 2 * (1 - d * p.1.2) / (1 - p.1.2)) / p.1.1) := by
  obtain ⟨⟨x, y⟩, h⟩ := p
  change x ≠ 0 at hx
  simp [edwards_weierstrass_equiv, fwd, hx, X, Y]

end TwistedEdwardsCurve
