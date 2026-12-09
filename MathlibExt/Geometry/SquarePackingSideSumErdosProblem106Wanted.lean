/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Packing `k² + 1` squares in the unit square (Erdős Problem 106)

Erdős Problem 106: draw `n` squares inside the unit square with no common interior point, and let
`f(n)` be the maximum possible sum of their side lengths. Is `f(k² + 1) = k`?

This module proves that the answer is no: seventeen squares, one of them tilted, have total side
length `2190452873 / 547596200 > 4`, so `f(17) > 4`.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Order.CompletePartialOrder

import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Algebra.Module.ModuleTopology

@[expose] public section

namespace MathlibExt.Geometry.SquarePackingSideSumErdosProblem106Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #106, https://www.erdosproblems.com/106 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006723 (`EP-106`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Squares may have any orientation: a square is the image of `[0, s]²` under a rotation by `θ`
followed by a translation, with `s > 0`. 'No common interior point' is read pairwise (pairwise
disjoint interiors) and 'inside' as contained in the closed unit square `[0, 1]²` of `ℝ × ℝ`. The
page notes that `f(k² + 1) ≥ k` is easy (`k² - 1` squares of side `1/k` and two of side `1/(2k)`),
so `f(k² + 1) = k` is the bound `f(k² + 1) ≤ k`, stated for every `k ≥ 1` (`k = 0` would ask `f(1) =
0`). Orientation matters: the page defines `g` as `f` with the additional assumption that the
squares have sides parallel to those of the unit square, and records `g(k² + 1) = k` (Baek, Koizumi
and Ueoro, arXiv:2411.07274).
-/

/-- The closed square with corner `(a, b)`, side `s` and rotation angle `θ`: the points
`(a, b) + x (cos θ, sin θ) + y (-sin θ, cos θ)` with `0 ≤ x, y ≤ s`. -/
def rotatedSquare (a b θ s : ℝ) : Set (ℝ × ℝ) :=
  {q | ∃ x ∈ Set.Icc 0 s, ∃ y ∈ Set.Icc 0 s,
    q = (a + x * Real.cos θ - y * Real.sin θ, b + x * Real.sin θ + y * Real.cos θ)}

/-- The closed unit square `[0, 1]²`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- Erdős's conjecture `f(k² + 1) = k` in its non-trivial half `f(k² + 1) ≤ k`: for every `k ≥ 1`,
any `k² + 1` squares of positive side (in any orientation) inside the unit square with pairwise
disjoint interiors have total side length at most `k`. -/
def squarePackingConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ a b θ s : Fin (k ^ 2 + 1) → ℝ, (∀ i, 0 < s i) →
    (∀ i, rotatedSquare (a i) (b i) (θ i) (s i) ⊆ unitSquare) →
    (∀ i j, i ≠ j → Disjoint (interior (rotatedSquare (a i) (b i) (θ i) (s i)))
      (interior (rotatedSquare (a j) (b j) (θ j) (s j)))) →
    ∑ i, s i ≤ k

/-!
### The packing of seventeen squares

The layout is the one described by Silverstein and Claude Opus 5 (github.com/Sprite143/
erdos-106-counterexample): sixteen axis-parallel squares, and a square of side `s` turned by the
angle `θ` with `cos θ = 255 / 257` and `sin θ = 32 / 257` that fits in a gap between them. The
rational data below were recomputed from the closed form of its description; nothing is run.

Every pair of squares is separated by one of the four edge directions of the two squares: with `d`
such a direction, the largest value of `⟨d, ·⟩` on one square is at most its least value on the
other. A square lies in the unit square when its largest and least values for `d = (1, 0)` and
`d = (0, 1)` are in `[0, 1]`. All of these are inequalities between rational numbers, checked in the
kernel.
-/

namespace Packing

/-- Five rationals, read as a square with corner `(a, b)`, side `s` and rotation angle `θ` with
`(C, S) = (cos θ, sin θ)`. The structure is raw data: it does not require `0 ≤ s` or
`C ^ 2 + S ^ 2 = 1`, and the geometric reading holds under the hypotheses of `bounds`. -/
structure Sq where
  /-- First coordinate of the corner. -/
  a : ℚ
  /-- Second coordinate of the corner. -/
  b : ℚ
  /-- The side length (intended to be nonnegative). -/
  s : ℚ
  /-- The intended cosine of the rotation angle. -/
  C : ℚ
  /-- The intended sine of the rotation angle. -/
  S : ℚ

/-- The upper end of the range of `d₁ x + d₂ y` over the square `q`, computed over the rationals.
It is the largest value when `0 ≤ q.s` and `(q.C, q.S)` is a cosine–sine pair, as in `bounds`. -/
def hi (q : Sq) (d : ℚ × ℚ) : ℚ :=
  d.1 * q.a + d.2 * q.b +
    q.s * (max 0 (d.1 * q.C + d.2 * q.S) + max 0 (-d.1 * q.S + d.2 * q.C))

/-- The lower end of the range of `d₁ x + d₂ y` over the square `q`, computed over the rationals.
It is the least value when `0 ≤ q.s` and `(q.C, q.S)` is a cosine–sine pair, as in `bounds`. -/
def lo (q : Sq) (d : ℚ × ℚ) : ℚ :=
  d.1 * q.a + d.2 * q.b +
    q.s * (min 0 (d.1 * q.C + d.2 * q.S) + min 0 (-d.1 * q.S + d.2 * q.C))

/-- The two edge directions of a square. -/
def dirs (q : Sq) : List (ℚ × ℚ) :=
  [(q.C, q.S), (-q.S, q.C)]

/-- Tests whether a nonzero edge direction of either square separates their projection
intervals, in either order: `true` when some such `d` has `hi p d ≤ lo q d` or
`hi q d ≤ lo p d`. -/
def sep (p q : Sq) : Bool :=
  (dirs p ++ dirs q).any fun d =>
    (d.1 != 0 || d.2 != 0) && (decide (hi p d ≤ lo q d) || decide (hi q d ≤ lo p d))

/-- The square lies in `[0, 1]²`. -/
def inside (q : Sq) : Bool :=
  decide (0 ≤ lo q (1, 0) ∧ hi q (1, 0) ≤ 1 ∧ 0 ≤ lo q (0, 1) ∧ hi q (0, 1) ≤ 1)

/-- The seventeen squares: `data i` looks up, by index `i`, the rational corner, side and
cosine–sine pair of the `i`-th square. -/
def data : Fin 17 → Sq := ![
  ⟨(0),
    (0),
    (1 / 4),
    (1),
    (0)⟩,
  ⟨(0),
    (1 / 4),
    (1 / 4),
    (1),
    (0)⟩,
  ⟨(0),
    (1 / 2),
    (1 / 4),
    (1),
    (0)⟩,
  ⟨(0),
    (3 / 4),
    (1 / 4),
    (1),
    (0)⟩,
  ⟨(1 / 4),
    (0),
    (41603787 / 219038480),
    (1),
    (0)⟩,
  ⟨(1 / 4),
    (41603787 / 219038480),
    (41603787 / 219038480),
    (1),
    (0)⟩,
  ⟨(1 / 4),
    (41603787 / 109519240),
    (41603787 / 219038480),
    (1),
    (0)⟩,
  ⟨(96363407 / 219038480),
    (0),
    (122675073 / 438076960),
    (1),
    (0)⟩,
  ⟨(96363407 / 219038480),
    (122675073 / 438076960),
    (122675073 / 438076960),
    (1),
    (0)⟩,
  ⟨(315401887 / 438076960),
    (0),
    (122675073 / 438076960),
    (1),
    (0)⟩,
  ⟨(315401887 / 438076960),
    (122675073 / 438076960),
    (122675073 / 438076960),
    (1),
    (0)⟩,
  ⟨(1 / 4),
    (203414719 / 273798100),
    (70383381 / 273798100),
    (1),
    (0)⟩,
  ⟨(69416453 / 136899050),
    (206315503 / 273798100),
    (67482597 / 273798100),
    (1),
    (0)⟩,
  ⟨(206315503 / 273798100),
    (206315503 / 273798100),
    (67482597 / 273798100),
    (1),
    (0)⟩,
  ⟨(335709553 / 547596200),
    (122675073 / 219038480),
    (211886647 / 1095192400),
    (1),
    (0)⟩,
  ⟨(883305753 / 1095192400),
    (122675073 / 219038480),
    (211886647 / 1095192400),
    (1),
    (0)⟩,
  ⟨(483157451 / 1095192400),
    (122675073 / 219038480),
    (189738217 / 1095192400),
    (255 / 257),
    (32 / 257)⟩]

theorem data_s_pos : ∀ i, 0 < (data i).s := by decide +kernel

theorem data_inside : ∀ i, inside (data i) = true := by decide +kernel

theorem data_sep : ∀ i j, i ≠ j → sep (data i) (data j) = true := by decide +kernel

theorem data_sum : ∑ i, (data i).s = 2190452873 / 547596200 := by decide +kernel

theorem data_trig : ∀ i : Fin 17, i ≠ 16 → (data i).C = 1 ∧ (data i).S = 0 := by decide +kernel

theorem data_trig_last : (data 16).C = 255 / 257 ∧ (data 16).S = 32 / 257 := by decide +kernel

/-- The real square with corner `(q.a, q.b)` and side `q.s`, rotated by the angle `θ`. The angle is
the argument `θ`; it is not read from `q.C` and `q.S`, which `bounds` relates to `θ` by
hypotheses. -/
def real (q : Sq) (θ : ℝ) : Set (ℝ × ℝ) :=
  rotatedSquare q.a q.b θ q.s

theorem bounds (q : Sq) (θ : ℝ) (hc : Real.cos θ = q.C) (hs : Real.sin θ = q.S) (h0 : 0 ≤ q.s)
    (d : ℚ × ℚ) {p : ℝ × ℝ} (hp : p ∈ real q θ) :
    ((lo q d : ℚ) : ℝ) ≤ d.1 * p.1 + d.2 * p.2 ∧ d.1 * p.1 + d.2 * p.2 ≤ ((hi q d : ℚ) : ℝ) := by
  obtain ⟨x, ⟨hx0, hx1⟩, y, ⟨hy0, hy1⟩, rfl⟩ := hp
  have hs0 : (0 : ℝ) ≤ q.s := by exact_mod_cast h0
  have key : ∀ m : ℝ, ((q.s : ℝ) * min 0 m ≤ x * m) ∧ (x * m ≤ (q.s : ℝ) * max 0 m) := by
    intro m
    rcases le_total 0 m with hm | hm
    · rw [min_eq_left hm, max_eq_right hm]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right hm, max_eq_left hm]
      exact ⟨by nlinarith, by nlinarith⟩
  have key' : ∀ m : ℝ, ((q.s : ℝ) * min 0 m ≤ y * m) ∧ (y * m ≤ (q.s : ℝ) * max 0 m) := by
    intro m
    rcases le_total 0 m with hm | hm
    · rw [min_eq_left hm, max_eq_right hm]
      exact ⟨by nlinarith, by nlinarith⟩
    · rw [min_eq_right hm, max_eq_left hm]
      exact ⟨by nlinarith, by nlinarith⟩
  have hx := key ((d.1 : ℝ) * q.C + (d.2 : ℝ) * q.S)
  have hy := key' (-(d.1 : ℝ) * q.S + (d.2 : ℝ) * q.C)
  have e : (d.1 : ℝ) * (q.a + x * Real.cos θ - y * Real.sin θ) +
      (d.2 : ℝ) * (q.b + x * Real.sin θ + y * Real.cos θ) =
      d.1 * q.a + d.2 * q.b + x * ((d.1 : ℝ) * q.C + (d.2 : ℝ) * q.S) +
        y * (-(d.1 : ℝ) * q.S + (d.2 : ℝ) * q.C) := by
    rw [hc, hs]
    ring
  simp only [lo, hi]
  push_cast
  change _ ≤ (d.1 : ℝ) * (q.a + x * Real.cos θ - y * Real.sin θ) +
      (d.2 : ℝ) * (q.b + x * Real.sin θ + y * Real.cos θ) ∧ _
  rw [e]
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]

theorem disjoint_interior_of_sep {P Q : Set (ℝ × ℝ)} (d : ℝ × ℝ) (h0 : d.1 ≠ 0 ∨ d.2 ≠ 0)
    {c : ℝ} (hP : ∀ p ∈ P, d.1 * p.1 + d.2 * p.2 ≤ c) (hQ : ∀ p ∈ Q, c ≤ d.1 * p.1 + d.2 * p.2) :
    Disjoint (interior P) (interior Q) := by
  rw [Set.disjoint_left]
  intro q hqP hqQ
  have h1 := hP q (interior_subset hqP)
  have h2 := hQ q (interior_subset hqQ)
  have hpos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    rcases h0 with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg d.2]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg d.1]
  have hnhds : P ∈ nhds q := mem_interior_iff_mem_nhds.mp hqP
  have hcont : Continuous fun t : ℝ => q + t • d :=
    continuous_const.add (continuous_id.smul continuous_const)
  have htend : Filter.Tendsto (fun t : ℝ => q + t • d) (nhds 0) (nhds q) := by
    simpa using hcont.tendsto 0
  have hev : ∀ᶠ t : ℝ in nhds 0, q + t • d ∈ P := htend.eventually hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem := hball (y := ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith)
  have h3 := hP _ hmem
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h3
  nlinarith [mul_pos (half_pos hε) hpos]

theorem sep_sound (p q : Sq) (θp θq : ℝ) (hp : Real.cos θp = p.C ∧ Real.sin θp = p.S)
    (hq : Real.cos θq = q.C ∧ Real.sin θq = q.S) (hp0 : 0 ≤ p.s) (hq0 : 0 ≤ q.s)
    (h : sep p q = true) :
    Disjoint (interior (real p θp)) (interior (real q θq)) := by
  simp only [sep, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨d, -, hd0, hd⟩ := h
  have hd0' : (d.1 : ℝ) ≠ 0 ∨ (d.2 : ℝ) ≠ 0 := by
    rcases hd0 with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rcases hd with hd | hd
  · refine disjoint_interior_of_sep ((d.1 : ℝ), (d.2 : ℝ)) hd0' (c := ((hi p d : ℚ) : ℝ)) ?_ ?_
    · intro x hx
      exact (bounds p θp hp.1 hp.2 hp0 d hx).2
    · intro x hx
      have := (bounds q θq hq.1 hq.2 hq0 d hx).1
      have hle : ((hi p d : ℚ) : ℝ) ≤ ((lo q d : ℚ) : ℝ) := by exact_mod_cast hd
      exact hle.trans this
  · refine disjoint_interior_of_sep ((-d.1 : ℝ), (-d.2 : ℝ)) ?_ (c := -((lo p d : ℚ) : ℝ)) ?_ ?_
    · rcases hd0' with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    · intro x hx
      have := (bounds p θp hp.1 hp.2 hp0 d hx).1
      simp only
      linarith
    · intro x hx
      have := (bounds q θq hq.1 hq.2 hq0 d hx).2
      have hle : ((hi q d : ℚ) : ℝ) ≤ ((lo p d : ℚ) : ℝ) := by exact_mod_cast hd
      simp only
      linarith

theorem inside_sound (q : Sq) (θ : ℝ) (hc : Real.cos θ = q.C) (hs : Real.sin θ = q.S)
    (h0 : 0 ≤ q.s) (h : inside q = true) : real q θ ⊆ unitSquare := by
  simp only [inside, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  intro p hp
  have b1 := bounds q θ hc hs h0 (1, 0) hp
  have b2 := bounds q θ hc hs h0 (0, 1) hp
  have r1 : (0 : ℝ) ≤ ((lo q (1, 0) : ℚ) : ℝ) := by exact_mod_cast h1
  have r2 : ((hi q (1, 0) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h2
  have r3 : (0 : ℝ) ≤ ((lo q (0, 1) : ℚ) : ℝ) := by exact_mod_cast h3
  have r4 : ((hi q (0, 1) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h4
  simp only [Rat.cast_one, Rat.cast_zero, one_mul, zero_mul, add_zero, zero_add] at b1 b2
  exact ⟨⟨by linarith [b1.1], by linarith [b1.2]⟩, ⟨by linarith [b2.1], by linarith [b2.2]⟩⟩

/-- The angle `arccos (255 / 257)`, whose cosine is `255 / 257` and sine is `32 / 257`. -/
noncomputable def θ0 : ℝ := Real.arccos (255 / 257)

theorem cos_θ0 : Real.cos θ0 = 255 / 257 := by
  unfold θ0
  rw [Real.cos_arccos] <;> norm_num

theorem sin_θ0 : Real.sin θ0 = 32 / 257 := by
  unfold θ0
  rw [Real.sin_arccos]
  have : (1 : ℝ) - (255 / 257) ^ 2 = (32 / 257) ^ 2 := by norm_num
  rw [this, Real.sqrt_sq (by norm_num)]

/-- The rotation angle of the `i`-th square: `θ0` at index `16` and `0` at every other index. -/
noncomputable def angle (i : Fin 17) : ℝ := if i = 16 then θ0 else 0

theorem angle_trig (i : Fin 17) :
    Real.cos (angle i) = (data i).C ∧ Real.sin (angle i) = (data i).S := by
  by_cases h : i = 16
  · subst h
    obtain ⟨h1, h2⟩ := data_trig_last
    simp only [angle, ite_true, cos_θ0, sin_θ0, h1, h2]
    norm_num
  · obtain ⟨h1, h2⟩ := data_trig i h
    simp [angle, h, h1, h2]

end Packing

open Packing in
/--
Erdős Problem 106 has a negative answer: seventeen squares in the unit square, sixteen axis-parallel
and one turned by `θ` with `cos θ = 255/257` and `sin θ = 32/257`, have pairwise disjoint interiors
and total side length `2190452873/547596200 > 4`, so `f(k² + 1) = k` fails at `k = 4` (`f(17) > 4`).
The kernel checks containment, pairwise separation and the sum on the rational data `Packing.data`.
Source: T. F. Bloom, Erdős Problems, Problem #106, https://www.erdosproblems.com/106; resolution:
the packing is due to Silverstein and Claude Opus 5, github.com/Sprite143/erdos-106-counterexample,
which gives exact rational coordinates and total side length 2190452873/547596200 = 4.000124...; the
proof here does not use that repository's code.
-/
theorem squarePackingConjecture_refuted : ¬ squarePackingConjecture := by
  intro h
  have hpos : ∀ i : Fin 17, 0 < ((data i).s : ℝ) := fun i => by exact_mod_cast data_s_pos i
  have hin : ∀ i : Fin 17,
      rotatedSquare ((data i).a : ℝ) ((data i).b : ℝ) (angle i) ((data i).s : ℝ) ⊆ unitSquare :=
    fun i => inside_sound (data i) (angle i) (angle_trig i).1 (angle_trig i).2
      (data_s_pos i).le (data_inside i)
  have hdisj : ∀ i j : Fin 17, i ≠ j →
      Disjoint (interior (rotatedSquare ((data i).a : ℝ) ((data i).b : ℝ) (angle i)
        ((data i).s : ℝ)))
        (interior (rotatedSquare ((data j).a : ℝ) ((data j).b : ℝ) (angle j)
          ((data j).s : ℝ))) :=
    fun i j hij => sep_sound (data i) (data j) (angle i) (angle j) (angle_trig i) (angle_trig j)
      (data_s_pos i).le (data_s_pos j).le (data_sep i j hij)
  have key := h 4 (by norm_num) (fun i : Fin 17 => ((data i).a : ℝ))
    (fun i : Fin 17 => ((data i).b : ℝ)) angle (fun i : Fin 17 => ((data i).s : ℝ)) hpos hin hdisj
  have hsum : ∑ i : Fin 17, ((data i).s : ℝ) = 2190452873 / 547596200 := by
    rw [← Rat.cast_sum, data_sum]
    norm_num
  have key' : ∑ i : Fin 17, ((data i).s : ℝ) ≤ ((4 : ℕ) : ℝ) := key
  rw [hsum] at key'
  norm_num at key'

end MathlibExt.Geometry.SquarePackingSideSumErdosProblem106Wanted
