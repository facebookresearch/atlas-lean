/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A joint cube density determines the conditional density on positive-mass fibers.**
Let $d(x, y) \ge 0$ be a joint density on $\{0,1\}^m \times \{0,1\}^n$ with uniform mean
$\mathbb E_x \mathbb E_y\, d(x, y) = 1$, where $x$ is the observed block and $y$ the remaining
block. Put $M(x) = \mathbb E_y\, d(x, y)$, and $C(x, y) = d(x, y)/M(x)$ when $M(x) \ne 0$; on a
fiber with $M(x) = 0$ set $C(x, \cdot) = 1$, a uniform fallback chosen by convention, not a
unique conditional law. Then $M \ge 0$ with $\mathbb E_x M(x) = 1$; $M(x) = 0$ if and only if
$d(x, y) = 0$ for every $y$; every row $C(x, \cdot)$ (fallback rows included) is nonnegative
with mean $1$; and for every test $t$,
$\mathbb E_x \mathbb E_y\, d(x, y)\, t(x, y)
= \mathbb E_x\, M(x)\, \mathbb E_y\, C(x, y)\, t(x, y)$.
Finally, if $M(x) > 0$, a function $q$ on $\{0,1\}^n$ satisfies
$M(x)\, \mathbb E_y\, q(y)\, t(y) = \mathbb E_y\, d(x, y)\, t(y)$ for every test $t$ if and
only if $q = C(x, \cdot)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.29(a,b), p. 88, asks for the marginal and conditional
densities after observing a substring. Both are computed here with the observed and free
coordinates grouped into two bit blocks. The test identities, zero marginal case and uniqueness
of the normalized conditional law on positive fibers are proved here. -/
theorem substring_density_disintegration {m n : ℕ} (d : BoolCube m → BoolCube n → ℝ)
    (hd : ∀ x y, 0 ≤ d x y) (mass : (𝔼 x, 𝔼 y, d x y) = 1) :
    let M := fun x => 𝔼 y,d x y
    let C := fun x y => if M x=0 then 1 else d x y/M x
    (∀ x,0 ≤ M x) ∧ (𝔼 x,M x)=1 ∧ (∀ x,M x=0 ↔ ∀ y,d x y=0) ∧
      (∀ x,(∀ y,0 ≤ C x y) ∧ (𝔼 y,C x y)=1) ∧
      (∀ t : BoolCube m → BoolCube n → ℝ,(𝔼 x,𝔼 y,d x y*t x y)=(𝔼 x,M x*(𝔼 y,C x y*t x y))) ∧
      ∀ x,0<M x → ∀ q : BoolCube n → ℝ,
        (∀ t : BoolCube n → ℝ,M x*(𝔼 y,q y*t y)=𝔼 y,d x y*t y) ↔ q=C x := by
  classical
  intro M C
  have nn x : 0 ≤ M x := expect_nonneg fun y _ => hd x y
  have zero x : M x=0 ↔ ∀ y,d x y=0 := by
    dsimp only [M]; rw [Finset.expect_eq_zero_iff_of_nonneg fun y _ => hd x y]; simp
  have point x y : M x*C x y=d x y := by
    dsimp only [C]; split_ifs with e
    · rw [e,(zero x).mp e]; ring
    · field_simp
  have law x (t : BoolCube n → ℝ) : M x*(𝔼 y,C x y*t y)=𝔼 y,d x y*t y := by
    rw [mul_expect]; simp_rw [←mul_assoc,point]
  refine ⟨nn,mass,zero,?_,fun t => expect_congr rfl (fun x _ => (law x (t x)).symm),?_⟩
  · intro x; dsimp only [C]; split_ifs with e
    · simp
    · refine ⟨fun y => div_nonneg (hd ..) (nn _),?_⟩; rw [←expect_div]; exact div_self e
  · intro x pos q; refine ⟨fun h => ?_,fun e => e ▸ law x⟩; funext y
    have e := (h (fun z => if z=y then 1 else 0)).trans (law x (fun z => if z=y then 1 else 0)).symm
    apply mul_left_cancel₀ pos.ne' at e
    simp only [expect_eq_sum_div_two_pow,mul_ite,mul_one,mul_zero,sum_ite_eq',
      mem_univ,ite_true] at e
    exact (div_left_inj₀ (by positivity : (2:ℝ)^n≠0)).mp e

end BooleanCube
