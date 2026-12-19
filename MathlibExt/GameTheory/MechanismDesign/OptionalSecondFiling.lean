/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # An irrevocable arbitration offer with a possible second filing

The model: the ideal award is uniform on the unit interval, the arbitrator selects the nearest
listed amount, and both endpoints zero and one are always listed. For a gap of nonnegative
width between neighbouring listed amounts, the two equal halves each contribute the integral
of the squared distance to their neighbouring offer, and the expected squared award error of a
menu is the sum of these contributions over its gaps.
-/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OptionalSecondFiling

/-- **Contribution of an offer gap to expected squared award error.** For every real $d$,
`gap d` is $2\int_0^{d/2} t^2\,dt = d^3/12$ (negative when $d < 0$, by the orientation of the
interval integral). For $d \ge 0$ it is the integral, over an interval of width $d$, of the
squared distance to the nearer endpoint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, describes choosing among
continuations. The arbitration rule and squared-error criterion are specified here. -/
def gap (d : ℝ) := 2*∫ t in (0 : ℝ)..d / 2, t ^ 2

/-- **Optional second filing selects a cubic compromise.** Write $g$ for `gap`. For a first
filing $x$ let $O(x)=g(x)+g(1-x)$ (the offers $0,x,1$), and for a second filing $y$ let
$T(x,y)=g(y)+g(x-y)+g(1-x)$ if $y\le x$ and $T(x,y)=g(x)+g(y-x)+g(1-y)$ otherwise (the offers
$0,x,y,1$). Let $\ell(x)=(1+x)/2$, the midpoint of $[x,1]$, and
$\mathrm{risk}(x)=\max(48\,O(x),\,108\,T(x,\ell(x)))$. Let $u=(7/20)^{1/3}$ and
$C=u/(1+u)$. The first filing is restricted to $[0,1/2]$. Then:

1. for every $x\in[0,1/2]$, $T(x,\ell(x))$ is the least value of $T(x,y)$ over $y\in[0,1]$;
2. $1/48$ is the least value of $O$ on $[0,1/2]$, and $1/108$ is the least value of $T(x,y)$
   over $x\in[0,1/2]$ and $y\in[0,1]$;
3. $20u^3=7$, $1/3<C<1/2$, and $48\,O(C)=108\,T(C,\ell(C))$, so $C$ equalizes the two loss
   ratios;
4. for every $x\in[0,1/2]$, $\mathrm{risk}(C)\le\mathrm{risk}(x)$, with equality if and only
   if $x=C$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, supplies the backward
comparison. The contingent menu and sharp first offer are derived here. -/
theorem filing : let I := Set.Icc (0 : ℝ) (1 / 2); let J := Set.Icc (0 : ℝ) 1
    let one := fun x => gap x + gap (1 - x)
    let two := fun x y => if y≤x then gap y + gap (x - y) + gap (1 - x)
      else gap x + gap (y - x) + gap (1 - y)
    let late := fun x => (1 + x) / 2; let risk := fun x => max (48 * one x) (108 * two x (late x))
    let u := (7 / 20 : ℝ) ^ ((3 : ℝ)⁻¹); let C := u / (1 + u)
    (∀ x ∈ I, IsLeast (two x '' J) (two x (late x))) ∧ IsLeast (one '' I) (1 / 48) ∧
      IsLeast {r | ∃ x ∈ I,∃ y ∈ J, r=two x y} (1 / 108) ∧
      20 * u ^ 3=7 ∧ 1 / 3<C ∧ C<1 / 2 ∧ 48 * one C=108 * two C (late C) ∧
      ∀ x ∈ I, risk C≤risk x ∧ (risk x=risk C ↔ x=C) := by
  intro I J one two late risk u C
  have calcGap d : gap d=d ^ 3 / 12 := by rw [gap, integral_pow]; norm_num; ring
  have first x : 12 * one x=x ^ 3 + (1 - x) ^ 3 := by dsimp [one]; rw [calcGap, calcGap]; ring
  have mid x (ix : x ∈ I) : 12 * two x (late x)=x ^ 3 + (1 - x) ^ 3 / 4 := by
    have lt : x<late x := by dsimp [late]; linarith [ix.2]
    dsimp only [two]; rw [ite_eq_right lt.not_ge]; simp_rw [calcGap]; dsimp [late]; ring
  have best x (ix : x ∈ I) : IsLeast (two x '' J) (two x (late x)) := by
    refine ⟨⟨late x,⟨by dsimp [late]; linarith [ix.1], by dsimp [late]; linarith [ix.2]⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, _, rfl⟩; have lo := mid x ix
    have split (a t : ℝ) (aa : 0≤a) : a ^ 3 / 4≤t ^ 3 + (a - t) ^ 3 := by
      nlinarith only [mul_nonneg aa (sq_nonneg (t - a / 2))]
    by_cases early : y≤x
    · have eq : 12 * two x y=y ^ 3 + (x - y) ^ 3 + (1 - x) ^ 3 := by
        dsimp only [two]; rw [ite_eq_left early]; simp_rw [calcGap]; ring
      have c := pow_le_pow_left₀ ix.1 (show x≤1 - x by linarith [ix.2]) 3
      nlinarith only [lo, eq, split x y ix.1, c]
    · have eq : 12 * two x y=x ^ 3 + (y - x) ^ 3 + (1 - y) ^ 3 := by
        dsimp only [two]; rw [ite_eq_right early]; simp_rw [calcGap]; ring
      nlinarith only [lo, eq, split (1 - x) (y - x) (show 0≤1 - x by linarith [ix.2])]
  have up : 0<u := Real.rpow_pos_of_pos (by norm_num) _
  have p3 : u ^ 3=7 / 20 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have u1 : u<1 := by by_contra! e; nlinarith only [p3, pow_le_pow_left₀ zero_le_one e 3]
  have uh : 1 / 2<u := by by_contra! e; nlinarith only [p3, pow_le_pow_left₀ up.le e 3]
  have cp : 0<1 + u := by linarith
  have c3 : 1 / 3<C := (lt_div_iff₀ cp).2 (by linarith)
  have c2 : C<1 / 2 := (div_lt_iff₀ cp).2 (by linarith)
  have ic : C ∈ I := ⟨by linarith, c2.le⟩
  have tie : 48 * one C=108 * two C (late C) := by
    have a := first C; have b := mid C ic
    have cube : 20 * C ^ 3=7 * (1 - C) ^ 3 := by dsimp [C]; field_simp; nlinarith only [p3]
    linarith only [a, b, cube]
  refine ⟨best, ?_, ?_, by linarith only [p3], c3, c2, tie, ?_⟩
  · refine ⟨⟨1 / 2,⟨by norm_num, le_rfl⟩, by nlinarith only [first (1 / 2)]⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩; nlinarith only [first x, sq_nonneg (x - 1 / 2)]
  · have it : (1 / 3 : ℝ) ∈ I := by constructor <;> norm_num
    refine ⟨⟨1 / 3, it, late (1 / 3), (by dsimp [late]; constructor <;> norm_num), ?_⟩, ?_⟩
    · nlinarith only [mid _ it]
    · rintro _ ⟨x, ix, y, iy, rfl⟩; have opt := (best _ ix).2 (show two x y ∈ _ from ⟨y, iy, rfl⟩)
      have positive : 0≤3 * x + 5 := by linarith [ix.1]
      nlinarith only [opt, mid x ix, mul_nonneg (sq_nonneg (3 * x - 1)) positive]
  · intro x ix; have rc : risk C=48 * one C := by dsimp [risk]; rw [← tie, max_self]
    have ne (e : x≠C) : risk C<risk x := by
      rcases lt_or_gt_of_ne e with l|g
      · apply lt_of_lt_of_le _ (le_max_left ..); rw [rc]
        nlinarith only [first x, first C, mul_pos (sub_pos.mpr l) (show 0<1 - C - x by linarith)]
      · apply lt_of_lt_of_le _ (le_max_right ..); rw [rc, tie]
        have l := sub_pos.mpr g; have a : 0<3 * C - 1 := by linarith
        have p := mul_pos (mul_pos l a) (show 0<C + 1 by linarith)
        have q := mul_nonneg (sq_nonneg (x - C)) (show 0≤9 * C + 3 by linarith)
        have t := mul_pos (sq_pos_of_pos l) l
        nlinarith only [mid x ix, mid C ic, p, q, t]
    by_cases e : x=C
    · subst x; simp
    · exact ⟨(ne e).le, fun h => False.elim ((ne e).ne h.symm), fun h => False.elim (e h)⟩

end MathlibExt.GameTheory.OptionalSecondFiling
