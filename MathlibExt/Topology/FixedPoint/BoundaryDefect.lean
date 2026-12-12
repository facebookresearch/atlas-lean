/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Convex.Basic
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Tactic

/-! # Sharp boundary errors for extensions from a normed ball -/

public section

open Metric Set

namespace MathlibExt.Topology.BoundaryDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem closedBall_fixed {c : E} {r : ℝ} (hr : 0 ≤ r) (g : closedBall c r → E)
    (hg : Continuous g) (into : ∀ x, g x ∈ closedBall c r) :
    ∃ x : closedBall c r, g x = x := by
  classical
  let f (x : E) := if hx : x ∈ closedBall c r then g ⟨x, hx⟩ else c
  have agree (x : closedBall c r) : f x = g x := dite_eq_left x.2
  have cont : ContinuousOn f (closedBall c r) :=
    continuousOn_iff_continuous_domRestrict.mpr (hg.congr fun x => (agree x).symm)
  obtain ⟨x, hx, eq⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    (isCompact_closedBall c r) (convex_closedBall c r) (nonempty_closedBall.mpr hr) cont
    (fun x hx => (agree ⟨x, hx⟩).symm ▸ into ⟨x, hx⟩)
  exact ⟨⟨x, hx⟩, (agree ⟨x, hx⟩).symm.trans eq⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem reflected_dist (c v : E) : dist (c - v) c = ‖v‖ := by
  rw [dist_eq_norm, show c - v - c = -v by abel, norm_neg]

/-- **A sphere-valued extension attains the full diameter as its boundary error.**
Let $E$ be a finite-dimensional real normed space, $c\in E$, and $r\ge0$. Every continuous
map $f$ from the closed ball of center $c$ and radius $r$ to its metric sphere sends some
sphere point $x$ to its antipode $2c-x$. On the sphere the greatest value of
$\operatorname{dist}(f(x),x)$ is exactly $2r$, and it is attained. At radius zero this is
zero; in dimension zero at positive radius no sphere-valued map exists.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 5.3 and 5.5, p. 113, ask for nonexistence of a retraction; 5.5 specifies Brouwer's
theorem. The attained antipode and exact maximum for arbitrary centers and radii are derived
here from the library's finite-dimensional convex fixed-point theorem. -/
theorem antipode_and_max_boundary_error {c : E} {r : ℝ} (hr : 0 ≤ r)
    (f : closedBall c r → sphere c r) (hf : Continuous f) :
    (∃ x : closedBall c r, (x : E) ∈ sphere c r ∧ (f x : E) = c - ((x : E) - c)) ∧
    IsGreatest {d : ℝ | ∃ x : closedBall c r, (x : E) ∈ sphere c r ∧ dist (f x : E) x = d}
      (2 * r) := by
  let g (x : closedBall c r) := c - ((f x : E) - c)
  have gx (x : closedBall c r) : dist (g x) c = r := by
    change dist (c - ((f x : E) - c)) c = r
    rw [reflected_dist, ← dist_eq_norm]; exact (f x).2
  obtain ⟨x, hx⟩ := closedBall_fixed hr g
    (continuous_const.sub ((continuous_subtype_val.comp hf).sub continuous_const))
    (fun x => (gx x).le)
  have xs : (x : E) ∈ sphere c r := hx ▸ gx x
  have antipode : (f x : E) = c - ((x : E) - c) := by rw [← hx]; dsimp [g]; abel
  have far : dist (f x : E) x = 2 * r := by
    have eq : (f x : E) - x = (2 : ℝ) • (c - (x : E)) := by rw [antipode, two_smul]; abel
    rw [dist_eq_norm, eq, norm_smul, ← dist_eq_norm c, dist_comm c, mem_sphere.mp xs]
    norm_num
  refine ⟨⟨x, xs, antipode⟩, ⟨x, xs, far⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  calc
    dist (f y : E) y ≤ dist (f y : E) c + dist c (y : E) := dist_triangle ..
    _ = 2 * r := by rw [mem_sphere.mp (f y).2, dist_comm c, mem_sphere.mp hy]; ring

/-- **A boundary-fixing sphere-valued map exists exactly at radius zero.**
In a finite-dimensional real normed space fix any center $c$ and radius $r\ge0$. There is a
continuous map from its closed ball to its metric sphere restricting to the identity on the
sphere if and only if $r=0$. The sphere here means the distance level set, so for $r=0$ it is
the singleton $\{c\}$ even when the ambient space is zero-dimensional.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercises 5.3 and 5.5, p. 113, ask for the qualitative obstruction, respectively via the
fixed-point property of retracts and via Brouwer's theorem for the Euclidean closed unit ball.
The arbitrary-center and zero-radius classification here uses the Brouwer route. -/
theorem retraction_iff_radius_zero {c : E} {r : ℝ} (hr : 0 ≤ r) :
    (∃ f : closedBall c r → sphere c r, Continuous f ∧
      ∀ x : closedBall c r, (x : E) ∈ sphere c r → (f x : E) = x) ↔ r = 0 := by
  constructor
  · rintro ⟨f, hf, ret⟩
    obtain ⟨x, hx, eq⟩ := (antipode_and_max_boundary_error hr f hf).2.1
    rw [ret x hx, dist_self] at eq; linarith
  · rintro rfl
    refine ⟨fun _ => ⟨c, by simp⟩, continuous_const, fun x _ => ?_⟩
    exact (dist_le_zero.mp (mem_closedBall.mp x.2)).symm

/-- **A bound on the boundary error forces a ball into the image.**
Let $E$ be a finite-dimensional real normed space, $c\in E$ and $r>0$. A continuous function
$f$ from the closed radius-$r$ ball about $c$ to $E$ moves each sphere point by at most
$\delta\in\mathbb R$. Then the image of $f$ contains the closed ball of radius $r-\delta$
about $c$, including its boundary. Thus even $\delta=r$ guarantees a preimage of $c$; for
$\delta>r$ the asserted inclusion is empty. No bound on interior values of $f$ is assumed.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.5, p. 113, asks for the obstruction to retraction of a Euclidean unit ball onto
its boundary. The image inclusion for approximate boundary data is a consequence developed
here, not an assertion of the exercise. -/
theorem closedBall_subset_range_of_boundary_error {c : E} {r δ : ℝ} (hr : 0 < r)
    (f : closedBall c r → E) (hf : Continuous f)
    (err : ∀ x : closedBall c r, (x : E) ∈ sphere c r → dist (f x) x ≤ δ) :
    closedBall c (r - δ) ⊆ range f := by
  intro y hy
  by_contra omitted
  let v (x : closedBall c r) := f x - y
  have vn x : 0 < ‖v x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun eq => omitted ⟨x, eq⟩)
  let k (x : closedBall c r) := r / ‖v x‖
  let g (x : closedBall c r) := c - k x • v x
  have kv (x : closedBall c r) : ‖k x • v x‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (vn x)), div_mul_cancel₀ _ (vn x).ne']
  have hv : Continuous v := hf.sub continuous_const
  have hcont : Continuous g := continuous_const.sub
    ((continuous_const.div hv.norm (fun x => (vn x).ne')).smul hv)
  have rad x : dist (g x) c = r := (reflected_dist ..).trans (kv x)
  obtain ⟨x, gx⟩ := closedBall_fixed hr.le g hcont (fun x => (rad x).le)
  have xs : (x : E) ∈ sphere c r := gx ▸ rad x
  have normEq : ‖v x - ((x : E) - c)‖ = ‖v x‖ + r := by
    have eq : v x - ((x : E) - c) = (1 + k x) • v x := by
      rw [← gx, add_smul, one_smul]; dsimp only [g]; abel
    rw [eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by dsimp [k]; positivity), add_mul,
      one_mul, div_mul_cancel₀ _ (vn x).ne']
  have upper : ‖v x - ((x : E) - c)‖ ≤ δ + dist y c := calc
    _ = ‖(f x - (x : E)) + (c-y)‖ := by congr 1; dsimp [v]; abel
    _ ≤ ‖f x - (x : E)‖ + ‖c-y‖ := norm_add_le ..
    _ ≤ _ := add_le_add (by simpa only [← dist_eq_norm] using err x xs)
      (by rw [← dist_eq_norm, dist_comm])
  rw [normEq] at upper
  have := mem_closedBall.mp hy; linarith [vn x]

/-- **Exact radius guaranteed by a uniform boundary error.**
Fix a center $c$ in a nontrivial finite-dimensional real normed space, and real numbers
$r>0$, $\delta\ge0$ and $s\ge0$. Consider all continuous maps from the closed ball of radius
$r$ about $c$ into the ambient space with displacement at most $\delta$ on its sphere. Every
such image contains the concentric closed ball of radius $s$ if and only if $s\le r-\delta$.
In particular, once $\delta>r$, even the center need not occur in the image.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 5.5, p. 113, asks for nonretraction only. The exact guaranteed radius under a boundary
error allowance is derived here rather than attributed to that question. -/
theorem universal_coverage_iff [Nontrivial E] (c : E) {r δ s : ℝ}
    (hr : 0 < r) (hδ : 0 ≤ δ) (hs : 0 ≤ s) :
    (∀ f : closedBall c r → E, Continuous f →
      (∀ x : closedBall c r, (x : E) ∈ sphere c r → dist (f x) x ≤ δ) →
      closedBall c s ⊆ range f) ↔ s ≤ r - δ := by
  constructor
  · intro allMaps
    obtain ⟨u, hu⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
    let f (x : closedBall c r) := (x : E) + δ • u
    have move (x : closedBall c r) : dist (f x) (x : E) = δ := by
      rw [dist_eq_norm, show f x - (x : E) = δ • u by dsimp [f]; abel,
        norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hδ, mul_one]
    have covers := allMaps f (continuous_subtype_val.add continuous_const) (fun x _ => (move x).le)
    have inside : c - s • u ∈ closedBall c s := by
      rw [mem_closedBall, reflected_dist, norm_smul, hu, Real.norm_eq_abs,
        abs_of_nonneg hs, mul_one]
    obtain ⟨x, hx⟩ := covers inside
    have eq : c - (x : E) = (s + δ) • u := by
      rw [add_smul]; change (x : E) + δ • u = c - s • u at hx; abel_nf at hx ⊢; grind -ring
    have le := mem_closedBall.mp x.2
    rw [dist_comm, dist_eq_norm, eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg hs hδ),
      hu, mul_one] at le
    linarith
  · intro bound f hf err
    exact (closedBall_subset_closedBall bound).trans
      (closedBall_subset_range_of_boundary_error hr f hf err)

end MathlibExt.Topology.BoundaryDefect
