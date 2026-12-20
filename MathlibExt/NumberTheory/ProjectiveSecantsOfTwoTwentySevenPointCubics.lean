/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SchoofSecants
open Finset
/-- $19$ is prime. -/
public instance primeFact : Fact (Nat.Prime 19) := ⟨by decide⟩
/-- The field $\mathbb F_{19}$. -/
public abbrev K := ZMod 19
/-- A projective point of a curve: `none` is the point at infinity $(0 : 1 : 0)$ and
`some (x, y)` is the affine point $(x : y : 1)$. -/
public abbrev Point := Option (K × K)
/-- A projective line of $\mathbb P^2(\mathbb F_{19})$: `none` is the line at infinity $Z = 0$,
`some (.inl c)` is the vertical line $x = c$ and `some (.inr (m, c))` is the line $y = mx + c$. -/
public abbrev Line := Option (K ⊕ (K × K))
/-- The coefficient of $x$: $2$ when `f` is true and $0$ when `f` is false. -/
public def a (f : Bool) : K := if f then 2 else 0
/-- The constant term: $1$ when `f` is true and $5$ when `f` is false. -/
public def b (f : Bool) : K := if f then 1 else 5
/-- Whether a point lies on $y^2 = x^3 + a x + b$; the point at infinity always does. -/
public def onCurve (f : Bool) : Point → Bool
  | none => true
  | some (x, y) => decide (y ^ 2 = x ^ 3 + a f * x + b f)
/-- The coefficients $(u, v, w)$ of the equation $uX + vY + wZ = 0$ of a line: $(0, 0, 1)$ for the
line at infinity, $(1, 0, -c)$ for $x = c$ and $(-m, 1, -c)$ for $y = mx + c$. -/
public def coeff : Line → K × K × K
  | none => (0, 0, 1)
  | some (.inl x) => (1, 0, -x)
  | some (.inr (m, c)) => (-m, 1, -c)
/-- The line with equation $uX + vY + wZ = 0$: $y = (-u/v)x - w/v$ if $v \ne 0$, else $x = -w/u$
if $u \ne 0$, else the line at infinity (also returned for $(0, 0, 0)$). -/
public def normal (u v w : K) : Line :=
  if v ≠ 0 then some (.inr (-u / v, -w / v))
  else if u ≠ 0 then some (.inl (-w / u)) else none
/-- Whether a point lies on a line: with $(u, v, w)$ = `coeff l`, the point at infinity lies on it
when $v = 0$, and $(x, y)$ when $ux + vy + w = 0$. -/
public def incidence (l : Line) (P : Point) : Bool :=
  let (u, v, w) := coeff l
  match P with
  | none => decide (v = 0)
  | some (x, y) => decide (u * x + v * y + w = 0)
/-- The finite set of projective points of the curve. -/
public def points (f : Bool) := univ.filter (onCurve f ·)
/-- The number of distinct points of the curve on a line. -/
public def size (f : Bool) (l : Line) := ((points f).filter (incidence l ·)).card
/-- The number of lines meeting the curve in exactly `k` distinct points. -/
public def frequency (f : Bool) (k : ℕ) := (univ.filter (fun l : Line => size f l = k)).card
/-- The values of `frequency` for $k = 0, 1, 2, 3$: $83, 165, 24, 109$ when `f` is true and
$81, 171, 18, 111$ when `f` is false. -/
public def answer (f : Bool) : Fin 4 → ℕ :=
  if f then ![83, 165, 24, 109] else ![81, 171, 18, 111]
/-- The flex condition. It holds at the point at infinity. At $(x, y)$ it asks that
$y \ne 0$ and that some slope $m$, with $c = y - mx$, satisfies $m^2 = 3x$,
$a - 2mc = 3x^2$ and $b - c^2 = -x^3$. -/
public def flex (f : Bool) : Point → Prop
  | none => True
  | some (x, y) =>
    y ≠ 0 ∧ ∃ m : K, let c := y - m * x
                    m ^ 2 = 3 * x ∧ a f - 2 * m * c = 3 * x ^ 2 ∧ b f - c ^ 2 = -x ^ 3
/-- The explicit flex set: the point at infinity with $(8, 4), (8, 15)$ when `f` is true, and with
$(0, 9), (0, 10), (8, 2), (8, 17), (12, 2), (12, 17), (18, 2), (18, 17)$ when `f` is false. -/
public def flexes (f : Bool) : Finset Point :=
  if f then {none, some (8, 4), some (8, 15)} else
    {none, some (0, 9), some (0, 10), some (8, 2), some (8, 17),
      some (12, 2), some (12, 17), some (18, 2), some (18, 17)}
private instance decFlex (f : Bool) (p : Point) : Decidable (flex f p) := by
  cases p with
  | none => exact isTrue trivial
  | some v => rcases v with ⟨x, y⟩; unfold flex; infer_instance
private def pts0 : Finset Point :=
  {none, some (0, 9), some (0, 10), some (1, 5),
    some (1, 14), some (5, 4), some (5, 15), some (7, 5),
    some (7, 14), some (8, 2), some (8, 17), some (10, 6),
    some (10, 13), some (11, 5), some (11, 14), some (12, 2),
    some (12, 17), some (13, 6), some (13, 13), some (15, 6),
    some (15, 13), some (16, 4), some (16, 15), some (17, 4),
    some (17, 15), some (18, 2), some (18, 17)}
private def pts1 : Finset Point :=
  {none, some (0, 1), some (0, 18), some (1, 2),
    some (1, 17), some (4, 4), some (4, 15), some (6, 1),
    some (6, 18), some (7, 4), some (7, 15), some (8, 4),
    some (8, 15), some (9, 8), some (9, 11), some (11, 9),
    some (11, 10), some (12, 9), some (12, 10), some (13, 1),
    some (13, 18), some (15, 9), some (15, 10), some (16, 5),
    some (16, 14), some (18, 6), some (18, 13)}
private def small (f : Bool) := if f then pts1 else pts0
private lemma small_eq (f : Bool) : points f = small f := by
  ext p; exact (by decide +kernel : ∀ (f : Bool) (p : Point), p ∈ points f ↔ p ∈ small f) f p
private def fast (f : Bool) (l : Line) := ((small f).filter (incidence l ·)).card
private lemma bridge (f : Bool) (l : Line) : size f l = fast f l := by
  unfold size fast; rw [small_eq]
private lemma form (u v w : K) (h : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ (u, v, w) =
      (s * (coeff (normal u v w)).1, s * (coeff (normal u v w)).2.1,
       s * (coeff (normal u v w)).2.2) := by
  by_cases hv : v = 0
  · subst v; by_cases hu : u = 0
    · subst u; refine ⟨w, by simpa using h, ?_⟩; simp [normal, coeff]
    · refine ⟨u, hu, ?_⟩; simp [normal, hu, coeff]; field_simp
  · refine ⟨v, hv, ?_⟩; simp [normal, hv, coeff]; field_simp; trivial
private lemma flex_law (f : Bool) (P : Point) : P ∈ flexes f ↔ P ∈ points f ∧ flex f P :=
  (by decide +kernel : ∀ (f : Bool) (P : Point), P ∈ flexes f ↔ P ∈ points f ∧ flex f P) f P
end SchoofSecants
open SchoofSecants

/-- **Projective line intersections with two cubics of order twenty-seven.**
Over $\mathbb F_{19}$ both $y^2=x^3+5$ and $y^2=x^3+2x+1$ have 27 projective rational points.
Of the 381 rational lines, the numbers meeting them in 0, 1, 2 or 3 distinct rational points are
$81,171,18,111$ and $83,165,24,109$, respectively. Both cubics have the flex at infinity.
The affine flexes are $(0,\pm9),(8,\pm2),(12,\pm2),(18,\pm2)$ and $(8,\pm4)$ respectively.
For finite slope $m$ and intercept $c$, triple contact at $x=r$ means that substitution gives
$x^3+ax+b-(mx+c)^2=(x-r)^3$. The vertical tangent at a root with $y=0$ is not a flex;
the line at infinity cuts out $X^3=0$. Schoof discusses the chord and tangent law;
these incidence and flex counts are derived here.

Source: René Schoof, *Counting points on elliptic curves over finite fields*, Journal de Théorie
des Nombres de Bordeaux 7 (1995), [§2, pp. 222–223](https://reneschoof.github.io/ctg.pdf#page=4). -/
public theorem projective_line_intersections_with_two_cubics_of_order_twenty_seven :
    (∀ (u v w : K), u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 → ∃ s : K, s ≠ 0 ∧
      (u, v, w) = (s * (coeff (normal u v w)).1, s * (coeff (normal u v w)).2.1,
                    s * (coeff (normal u v w)).2.2)) ∧
    (∀ l : Line, normal (coeff l).1 (coeff l).2.1 (coeff l).2.2 = l) ∧
    Fintype.card Line = 381 ∧ (∀ f : Bool, (points f).card = 27) ∧
    (∀ (f : Bool) (l : Line), size f l ≤ 3) ∧
    (∀ (f : Bool) (k : Fin 4), frequency f k = answer f k) ∧
    (∀ (f : Bool) (P : Point), P ∈ flexes f ↔ P ∈ points f ∧ flex f P) := by
  refine ⟨form, by decide +kernel, by decide +kernel, ?_, ?_, ?_, flex_law⟩
  · intro f; rw [small_eq]; cases f <;> decide +kernel
  · simp_rw [bridge]; decide +kernel
  · unfold frequency; simp_rw [bridge]; decide +kernel
end MetaMathlibExt
