/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Equal take-home pay after sharing tips -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TipPoolEqualizingShare
open Finset

/-- **Take-home pay after effort responds to the fraction of tips retained.** Server
$i$ starts with baseline receipts $b_i$. Generating another $z$ in tips costs
$z^2/(2a_i)$ with $a_i>0$. All keep a fraction $x$ and share the rest equally.
The marginal return is $t=x+(1-x)/n$ in a team of size $n$. The optimal additional
tips $a_i t$ are an input to the net pay calculation; the common pool includes
each worker's own contribution. Subtract effort cost before comparing earnings.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
returns. The sharing rule and quadratic response are specified here. -/
def net {I : Type*} [Fintype I] (a b : I → ℝ) (x : ℝ) (i : I) :=
  let u : ℝ := 1 / Fintype.card I; let t := x + (1 - x) * u
  x * (b i + a i * t) + (1 - x) * u * (∑ j, (b j + a j * t)) - a i * t ^ 2 / 2

/-- **Net earnings can be equalized only along one baseline-productivity line.**
For a finite team of at least two with positive, not all equal productivities, fix
two servers of different productivities. Let $k$ be the slope of their baseline
receipts against productivity. Some retention fraction in $[0,1]$ equalizes every
server's net pay exactly when all baselines have that same affine slope and
$k≥-1/2$. If feasible the fraction is unique, is positive, and for $u=1/n$ solves
$(1-u^2)x^2+2(k+u^2)x-u^2=0$. No pooling is needed precisely at the lower slope
endpoint. Full pooling cannot equalize net pay because effort costs still differ.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, provides the payoff
context. The team-wide equalization criterion is derived here. -/
theorem pooling {I : Type*} [Fintype I] (a b : I → ℝ) (i j : I) (unequal : a i ≠ a j)
    (many : 2 ≤ Fintype.card I) :
    let u : ℝ := 1 / Fintype.card I; let k := (b i - b j) / (a i - a j)
    let line := ∀ l, b l - b j=k * (a l - a j)
    let P := fun x : ℝ => (1 - u ^ 2) * x ^ 2 + 2 * (k + u ^ 2) * x - u ^ 2
    let ok := fun x : ℝ => (∀ l, 0<a l) ∧ x ∈ Set.Icc 0 1 ∧ ∀ l, net a b x l=net a b x j
    (∀ x, ok x ↔ (∀ l, 0<a l) ∧ x ∈ Set.Ioc 0 1 ∧ line ∧ P x=0) ∧
      ((∃! x, ok x) ↔ (∀ l, 0<a l) ∧ line ∧ -(1 / 2)≤k) ∧
      (ok 1 ↔ (∀ l, 0<a l) ∧ line ∧ k= -(1 / 2)) := by
  intro u k line P ok
  have nc : (2 : ℝ)≤Fintype.card I := by exact_mod_cast many
  have un : 0<u := one_div_pos.mpr (by linarith)
  have us : u<1 := (div_lt_iff₀ (by linarith : (0 : ℝ)<Fintype.card I)).2 (by linarith)
  have A : 0<1 - u ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr us) (show 0<1 + u by linarith)]
  have pair : k * (a i - a j)=b i - b j := div_mul_cancel₀ _ (sub_ne_zero.mpr unequal)
  have diff x l : 2 * (net a b x l - net a b x j)=
      2 * x * ((b l - b j) - k * (a l - a j)) + (a l - a j) * P x := by dsimp [net, P, u]; ring
  have rule x : ok x ↔ (∀ l, 0<a l) ∧ x ∈ Set.Ioc 0 1 ∧ line ∧ P x=0 := by
    constructor
    · rintro ⟨ap, h, all⟩; have e := diff x i; rw [all i, pair] at e
      have px : P x=0 :=
        (mul_eq_zero.mp (show (a i - a j) * P x=0 by linarith only [e])).resolve_left
          (sub_ne_zero.mpr unequal)
      have xp : 0<x := by
        rcases eq_or_lt_of_le h.1 with z|pos
        · rw [← z] at px; dsimp [P] at px; nlinarith only [px, sq_pos_of_pos un]
        · exact pos
      refine ⟨ap,⟨xp, h.2⟩, ?_, px⟩; intro l; have val := diff x l; rw [all l, px] at val
      have cancel : (2 * x) * ((b l - b j) - k * (a l - a j))=0 := by linarith only [val]
      exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left (by positivity))
    · rintro ⟨ap, h, ln, px⟩; refine ⟨ap,⟨h.1.le, h.2⟩, ?_⟩; intro l
      have val := diff x l; rw [ln l, px] at val; linarith only [val]
  have key x y : y * P x - x * P y=(x - y) * ((1 - u ^ 2) * x * y + u ^ 2) := by dsimp [P]; ring
  have one : P 1=1 + 2 * k := by dsimp [P]; ring
  refine ⟨rule, ?_, ?_⟩
  · constructor
    · rintro ⟨x, h, _⟩; obtain ⟨ap, hx, ln, px⟩ := (rule x).1 h
      have z := key x 1; rw [px, one] at z
      have g := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2)
        (show 0≤(1 - u ^ 2) * x * 1 + u ^ 2 by nlinarith only [mul_pos A hx.1, sq_nonneg u])
      refine ⟨ap, ln, ?_⟩; by_contra no
      nlinarith only [z, g, mul_neg_of_pos_of_neg hx.1 (show 1 + 2 * k<0 by linarith)]
    · rintro ⟨ap, ln, lim⟩; let B := k + u ^ 2
      let S := Real.sqrt (B ^ 2 + (1 - u ^ 2) * u ^ 2)
      have delta := mul_pos A (sq_pos_of_pos un)
      have root : S ^ 2=B ^ 2 + (1 - u ^ 2) * u ^ 2 := Real.sq_sqrt (by positivity)
      have sn : 0≤S := Real.sqrt_nonneg _
      have gt : B<S := by
        by_contra no; have le := not_lt.mp no
        nlinarith only [root, delta, mul_nonneg (sub_nonneg.mpr le) (show 0≤B + S by linarith)]
      let x := (S - B) / (1 - u ^ 2); have xp : 0<x := div_pos (sub_pos.mpr gt) A
      have xeq : x * (1 - u ^ 2)=S - B := div_mul_cancel₀ _ A.ne'
      have px : P x=0 := by
        apply (mul_left_inj' A.ne').mp; dsimp [P]
        dsimp [B] at xeq root; nlinarith only [root, congrArg (fun z : ℝ => z ^ 2) xeq,
          congrArg (fun z : ℝ => 2 * (k + u ^ 2) * z) xeq]
      have x1 : x≤1 := by
        by_contra no; have z := key x 1; rw [px, one] at z
        have g := mul_pos (sub_pos.mpr (lt_of_not_ge no))
          (show 0<(1 - u ^ 2) * x * 1 + u ^ 2 by positivity)
        nlinarith only [z, g, mul_nonneg xp.le (show 0≤1 + 2 * k by linarith)]
      refine ⟨x, (rule _).2 ⟨ap,⟨xp, x1⟩, ln, px⟩, ?_⟩; intro y hy
      obtain ⟨_, yr, _, py⟩ := (rule _).1 hy; have z := key y x; rw [py, px] at z
      have nz : 0<(1 - u ^ 2) * y * x + u ^ 2 :=
        add_pos (mul_pos (mul_pos A yr.1) xp) (sq_pos_of_pos un)
      have cancel : (y - x) * ((1 - u ^ 2) * y * x + u ^ 2)=0 := by linarith only [z]
      exact sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_right nz.ne')
  · rw [rule, one]; constructor
    · rintro ⟨ap, _, ln, eq⟩; exact ⟨ap, ln, by linarith only [eq]⟩
    · rintro ⟨ap, ln, eq⟩; exact ⟨ap,⟨zero_lt_one, le_rfl⟩, ln, by linarith only [eq]⟩

end MathlibExt.GameTheory.TipPoolEqualizingShare
