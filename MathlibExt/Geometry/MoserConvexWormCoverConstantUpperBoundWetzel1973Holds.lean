/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.MoserWormCover
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import MathlibExt.Geometry.MoserWormCover.UpperBoundPiOverFour

/-!
# The convex worm cover constant is at most 0.34501

This module states `upperBoundWetzel1973`, that the convex worm cover constant is at most
`0.34501`, and proves it as `upperBoundWetzel1973_holds` by exhibiting a convex universal cover of
smaller area.

The cover is the circular sector with apex `0`, symmetric about the positive real axis, of
half-angle `θ = 3π/8` and radius `1 / (2 sin θ)`, with the part `Re z < 1/100` near the apex cut
off. Wetzel's sectors of half-angle `θ` and radius `1 / (2 sin θ)` cover every unit arc; their
least area, attained at the least positive root of `tan θ = 2θ`, is about `0.3450125`, slightly
above `0.34501`, which is why the apex is cut.

To place a unit arc, rotate its endpoint chord to be vertical and translate so that the two
endpoints are mirror images in the real axis. Folding the upper half-plane onto the lower one
turns the arc into a closed curve of length at most one that meets the real axis. Translate
horizontally until the folded curve touches the lower side of the sector. Reflecting a point of
the folded curve across that side and across the real axis bounds twice its distance from the apex
times `sin θ` by the perimeter of a triangle inscribed in the folded curve, hence by one; this is
Wetzel's argument. If some point of the placed arc has real part below `1/100`, every point lies
within `1/2 + 1/(100 cos θ)` of the apex, and a further shift by `1/100` along the real axis moves
the arc into the cut sector.

In polar coordinates the cut sector lies in `[1/100, 1/(2 sin θ)] × [-θ, θ]`, so its area is at
most `θ (1/(4 sin² θ) - 1/100²) < 0.34501`.

## References

* *Optimization Problems*, constant 13a (Moser's worm problem),
  https://github.com/teorth/optimizationproblems/blob/2c1968cd520b60f1cf3cf50749f7285e800e4e15/constants/13a.md.
* John E. Wetzel, *Sectorial Covers for Curves of Constant Length*, Canadian Mathematical
  Bulletin **16** (1973), no. 3, 367–375. Theorem 5 (p. 369) gives the sectorial covers of
  radius `(L/2) csc θ` and vertex angle `2θ`, and Corollary 6 (p. 370) their least area.
  https://doi.org/10.4153/CMB-1973-058-8
-/

@[expose] public section

open MeasureTheory Set ComplexConjugate

namespace MoserConvexWormCoverConstant

/-- **Proposition: the convex worm cover constant is at most 0.34501.** A unit arc is a
continuous curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$. The convex worm cover
constant is the infimum of the areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$
that contain, for every unit arc $\gamma$, the image of $\gamma$ under some rotation followed by
a translation. This proposition states that the convex worm cover constant is at most $0.34501$.

Source: Optimization Problems, constant 13a (frozen 2c1968cd); source-specific interval-arc
adaptation.
-/
def upperBoundWetzel1973 : Prop := convexWormCoverConstant ≤ (34501 : ℝ) / 100000

/-- Fold the plane onto the closed lower half-plane: points of the upper half-plane are reflected
across the real axis. -/
private def fold (z : ℂ) : ℂ := ⟨z.re, -|z.im|⟩

/-- Folding preserves the norm. -/
private theorem norm_fold (z : ℂ) : ‖fold z‖ = ‖z‖ := by
  simp only [Complex.norm_def, fold, Complex.normSq_apply, neg_mul_neg,
    abs_mul_abs_self]

/-- A point and its mirror image in the real axis fold to the same point. -/
private theorem fold_conj (z : ℂ) : fold (conj z) = fold z := by
  apply Complex.ext <;> simp [fold]

/-- Folding does not increase distances. -/
private theorem dist_fold_le (z w : ℂ) : dist (fold z) (fold w) ≤ dist z w := by
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im]
  apply Real.sqrt_le_sqrt
  have h : (-|z.im| - -|w.im|) ^ 2 ≤ (z.im - w.im) ^ 2 := by
    rw [sq_le_sq, show -|z.im| - -|w.im| = -(|z.im| - |w.im|) by ring, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub _ _
  simpa only [fold, add_le_add_iff_left] using h

/-- Let `c ^ 2 + s ^ 2 = 1` and `0 ≤ s`. If `Y` lies on the line `s * Re w + c * Im w = 0` and
`Z` on the real axis, then `2 * s * ‖X‖` is at most the perimeter of the triangle `X Y Z`: the
images of `X` under the reflections in these two lines are `2 * s * ‖X‖` apart. -/
private theorem two_mul_norm_le {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) {X Y Z : ℂ}
    (hY : s * Y.re + c * Y.im = 0) (hZ : Z.im = 0) :
    2 * s * ‖X‖ ≤ dist X Y + dist Y Z + dist Z X := by
  set w : ℂ := ⟨c ^ 2 - s ^ 2, -(2 * s * c)⟩ with hw
  have hwY : w * conj Y = Y := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, hw]
      linear_combination (-2 * s) * hY + Y.re * hcs
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, hw]
      linear_combination (-2 * c) * hY + Y.im * hcs
  have hwn : ‖w‖ = 1 := by
    rw [Complex.norm_def, hw, Complex.normSq_mk]
    rw [show (c ^ 2 - s ^ 2) * (c ^ 2 - s ^ 2) + -(2 * s * c) * -(2 * s * c) = 1 by
      linear_combination (c ^ 2 + s ^ 2 + 1) * hcs, Real.sqrt_one]
  have hw1 : ‖w - 1‖ = 2 * s := by
    have h : w - 1 = ⟨c ^ 2 - s ^ 2 - 1, -(2 * s * c)⟩ := by
      apply Complex.ext <;> simp [hw]
    rw [Complex.norm_def, h, Complex.normSq_mk]
    rw [show (c ^ 2 - s ^ 2 - 1) * (c ^ 2 - s ^ 2 - 1) + -(2 * s * c) * -(2 * s * c) =
      (2 * s) ^ 2 by linear_combination (c ^ 2 + s ^ 2 - 1) * hcs,
      Real.sqrt_sq (by positivity)]
  have hZc : conj Z = Z := Complex.conj_eq_iff_im.mpr hZ
  have h1 : ‖w * conj X - Y‖ = ‖X - Y‖ := by
    conv_lhs => rw [← hwY]
    rw [← mul_sub, norm_mul, hwn, one_mul, ← map_sub, Complex.norm_conj]
  have h2 : ‖Z - conj X‖ = ‖Z - X‖ := by
    conv_lhs => rw [← hZc]
    rw [← map_sub, Complex.norm_conj]
  calc 2 * s * ‖X‖ = ‖w * conj X - conj X‖ := by
        rw [← sub_one_mul, norm_mul, hw1, Complex.norm_conj]
    _ ≤ ‖w * conj X - Y‖ + ‖Y - Z‖ + ‖Z - conj X‖ :=
        (norm_sub_le_norm_sub_add_norm_sub _ Z _).trans
          (add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ Y _) _)
    _ = dist X Y + dist Y Z + dist Z X := by
        rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2]

/-- The polygonal path along a unit arc from its start through three ordered parameters to its
end has length at most one. -/
private theorem four_chords_le_one (arc : UnitArc) {u v w : ArcParameter} (huv : u ≤ v)
    (hvw : v ≤ w) :
    dist (arc.path 0) (arc.path u) + dist (arc.path u) (arc.path v) +
      dist (arc.path v) (arc.path w) + dist (arc.path w) (arc.path 1) ≤ 1 := by
  let p : ℕ → ArcParameter
    | 0 => 0
    | 1 => u
    | 2 => v
    | 3 => w
    | _ => 1
  have hp : Monotone p := by
    apply monotone_nat_of_le_succ
    rintro (_ | _ | _ | _ | i)
    exacts [u.2.1, huv, hvw, w.2.2, le_rfl]
  have h := eVariationOn.sum_le (f := arc.path) (n := 4) hp (fun i => mem_univ (p i))
  rw [arc.length_eq_one] at h
  simpa [Finset.sum_range_succ, p, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg dist_nonneg dist_nonneg) dist_nonneg)
      dist_nonneg, ENNReal.ofReal_le_one, dist_comm] using h

/-- Let `F` be a curve whose polygonal paths from `F 0` through three ordered parameters to `F 1`
have length at most one, and whose endpoints fold to the same point. Then the folded points at
ordered parameters `u ≤ v ≤ w` span a triangle of perimeter at most one. -/
private theorem perimeter_sorted {F : ArcParameter → ℂ}
    (hchain : ∀ u v w : ArcParameter, u ≤ v → v ≤ w →
      dist (F 0) (F u) + dist (F u) (F v) + dist (F v) (F w) + dist (F w) (F 1) ≤ 1)
    (hend : fold (F 0) = fold (F 1)) {u v w : ArcParameter} (huv : u ≤ v) (hvw : v ≤ w) :
    dist (fold (F u)) (fold (F v)) + dist (fold (F v)) (fold (F w)) +
      dist (fold (F w)) (fold (F u)) ≤ 1 := by
  have h1 := dist_triangle (fold (F w)) (fold (F 1)) (fold (F u))
  have h2 : dist (fold (F 1)) (fold (F u)) ≤ dist (F 0) (F u) := by
    rw [← hend]
    exact dist_fold_le _ _
  linarith [hchain u v w huv hvw, dist_fold_le (F u) (F v), dist_fold_le (F v) (F w),
    dist_fold_le (F w) (F 1)]

/-- Let `F` be a curve whose polygonal paths from `F 0` through three ordered parameters to `F 1`
have length at most one, and whose endpoints fold to the same point. Then the folded points at any
three parameters span a triangle of perimeter at most one. -/
private theorem perimeter_le {F : ArcParameter → ℂ}
    (hchain : ∀ u v w : ArcParameter, u ≤ v → v ≤ w →
      dist (F 0) (F u) + dist (F u) (F v) + dist (F v) (F w) + dist (F w) (F 1) ≤ 1)
    (hend : fold (F 0) = fold (F 1)) (u v w : ArcParameter) :
    dist (fold (F u)) (fold (F v)) + dist (fold (F v)) (fold (F w)) +
      dist (fold (F w)) (fold (F u)) ≤ 1 := by
  have hu := dist_comm (fold (F u)) (fold (F v))
  have hv := dist_comm (fold (F v)) (fold (F w))
  have hw := dist_comm (fold (F w)) (fold (F u))
  rcases le_total u v with h1 | h1 <;> rcases le_total v w with h2 | h2 <;>
    rcases le_total u w with h3 | h3
  · exact perimeter_sorted hchain hend h1 h2
  · exact perimeter_sorted hchain hend h1 h2
  · linarith [perimeter_sorted hchain hend h3 h2]
  · linarith [perimeter_sorted hchain hend h3 h1]
  · linarith [perimeter_sorted hchain hend h1 h3]
  · linarith [perimeter_sorted hchain hend h2 h3]
  · linarith [perimeter_sorted hchain hend h2 h1]
  · linarith [perimeter_sorted hchain hend h2 h1]

/-- Let `c ^ 2 + s ^ 2 = 1` and `0 ≤ s`, and let `F` be a curve whose polygonal paths from `F 0`
through three ordered parameters to `F 1` have length at most one, with `F 0` the mirror image of
`F 1` in the real axis and `Im ∘ F` continuous. If some point `F y` satisfies
`s * Re (F y) = c * |Im (F y)|`, so that its folded image lies on the line
`s * Re w + c * Im w = 0`, then every point of `F` lies in the closed disk of radius
`1 / (2 * s)` about `0`. -/
private theorem norm_le_of_touch {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s)
    {F : ArcParameter → ℂ}
    (hchain : ∀ u v w : ArcParameter, u ≤ v → v ≤ w →
      dist (F 0) (F u) + dist (F u) (F v) + dist (F v) (F w) + dist (F w) (F 1) ≤ 1)
    (hconj : F 0 = conj (F 1)) (hcont : Continuous fun t => (F t).im) {y : ArcParameter}
    (hy : s * (F y).re = c * |(F y).im|) (t : ArcParameter) : 2 * s * ‖F t‖ ≤ 1 := by
  have h01 : (F 0).im = -(F 1).im := by rw [hconj, Complex.conj_im]
  have hend : fold (F 0) = fold (F 1) := by rw [hconj, fold_conj]
  obtain ⟨z, hz⟩ : ∃ z, (F z).im = 0 := by
    rcases le_total (F 0).im 0 with h | h
    · exact intermediate_value_univ 0 1 hcont ⟨h, by linarith⟩
    · exact intermediate_value_univ 1 0 hcont ⟨by linarith, h⟩
  have key := two_mul_norm_le hcs hs (X := fold (F t)) (Y := fold (F y)) (Z := fold (F z))
    (by simp only [fold]; linarith) (by simp [fold, hz])
  rw [norm_fold] at key
  linarith [perimeter_le hchain hend t y z]

/-- Let `c ^ 2 + s ^ 2 = 1`, `0 ≤ c` and `0 < s`. A point `z` with `c * |Im z| ≤ s * Re z`
satisfies `c * ‖z‖ ≤ Re z`. -/
private theorem mul_norm_le_re {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) (hs : 0 < s)
    {z : ℂ} (hz : c * |z.im| ≤ s * z.re) : c * ‖z‖ ≤ z.re := by
  have hre : 0 ≤ z.re := by
    have : 0 ≤ s * z.re := (mul_nonneg hc (abs_nonneg _)).trans hz
    nlinarith
  have h1 : (c * |z.im|) ^ 2 ≤ (s * z.re) ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : (c * ‖z‖) ^ 2 ≤ z.re ^ 2 := by
    rw [mul_pow, h2]
    rw [mul_pow, mul_pow, sq_abs] at h1
    linarith [show c ^ 2 * z.re ^ 2 + s ^ 2 * z.re ^ 2 = z.re ^ 2 by
      linear_combination z.re ^ 2 * hcs]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hre)

/-- Let `c ^ 2 + s ^ 2 = 1`, `0 ≤ c` and `0 ≤ s`. A point `z` with `c * |Im z| ≤ s * Re z`
satisfies `|Im z| ≤ s * ‖z‖`. -/
private theorem abs_im_le {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) (hs : 0 ≤ s)
    {z : ℂ} (hz : c * |z.im| ≤ s * z.re) : |z.im| ≤ s * ‖z‖ := by
  have h1 : (c * |z.im|) ^ 2 ≤ (s * z.re) ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hsq : z.im ^ 2 ≤ (s * ‖z‖) ^ 2 := by
    rw [mul_pow, h2]
    rw [mul_pow, mul_pow, sq_abs] at h1
    linarith [show c ^ 2 * z.im ^ 2 + s ^ 2 * z.im ^ 2 = z.im ^ 2 by
      linear_combination z.im ^ 2 * hcs]
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- The points `z` with `2 * s * ‖z‖ ≤ 1`, `c * |Im z| ≤ s * Re z` and `1 / 100 ≤ Re z`. For
`c = cos θ` and `s = sin θ` with `0 < θ < π / 2` this is the sector with apex `0`, symmetric about
the positive real axis, of half-angle `θ` and radius `1 / (2 * s)`, with the part `Re z < 1 / 100`
cut off. -/
private def cutSector (c s : ℝ) : Set ℂ :=
  {z | 2 * s * ‖z‖ ≤ 1 ∧ c * |z.im| ≤ s * z.re ∧ 1 / 100 ≤ z.re}

/-- For `0 ≤ c` and `0 ≤ s` the set `cutSector c s` is convex. -/
private theorem convex_cutSector {c s : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) :
    Convex ℝ (cutSector c s) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · have h := norm_add_le (a • x) (b • y)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h
    nlinarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb,
      mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 * s)]
  · simp only [Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul]
    have h := abs_add_le (a * x.im) (b * y.im)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb,
      mul_le_mul_of_nonneg_left h hc]
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb]

/-- Let `c ^ 2 + s ^ 2 = 1`, `0 < c`, `0 < s` and `2 * s * (1 / 2 + 1 / 100 / c + 1 / 100) ≤ 1`.
Then `cutSector c s` covers every unit arc. -/
private theorem cutSector_covers {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 < c) (hs : 0 < s)
    (hroom : 2 * s * (1 / 2 + 1 / 100 / c + 1 / 100) ≤ 1) :
    CoversEveryUnitArc (cutSector c s) := by
  intro arc
  set chord := arc.path 1 - arc.path 0
  set angle : ℝ := Real.pi / 2 - chord.arg with hangle
  set rot := Complex.exp (angle * Complex.I) with hrot_def
  have hrot : rot * chord = Complex.I * ‖chord‖ := by
    have h := Complex.norm_mul_exp_arg_mul_I chord
    have he : rot = Complex.I / Complex.exp (chord.arg * Complex.I) := by
      rw [hrot_def, hangle, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    rw [he, div_mul_eq_mul_div, div_eq_iff (Complex.exp_ne_zero _), mul_assoc, h]
  set q : ArcParameter → ℂ := fun t => rot * arc.path t with hq_def
  have hqc : Continuous q := continuous_const.mul arc.path.continuous
  have hqre : (q 1).re = (q 0).re := by
    have hq : q 1 - q 0 = Complex.I * ‖chord‖ := by
      simp only [hq_def, ← mul_sub]
      exact hrot
    simpa [sub_eq_zero] using congrArg Complex.re hq
  set b : ℝ := -((q 0).im + (q 1).im) / 2 with hb
  set φ : ArcParameter → ℝ := fun t => s * (q t).re - c * |(q t).im + b| with hφ
  have hφc : Continuous φ :=
    (continuous_const.mul (Complex.continuous_re.comp hqc)).sub
      (continuous_const.mul ((Complex.continuous_im.comp hqc).add continuous_const).abs)
  obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty hφc.continuousOn
  set τ : ℝ → ℂ := fun e => ((e - φ y / s : ℝ) : ℂ) + (b : ℂ) * Complex.I with hτ
  set F : ℝ → ArcParameter → ℂ := fun e t => move angle (τ e) (arc.path t)
  have hFq (e : ℝ) (t : ArcParameter) : F e t = q t + τ e := rfl
  have hFre (e : ℝ) (t : ArcParameter) : (F e t).re = (q t).re + (e - φ y / s) := by
    simp [hFq, hτ]
  have hFim (e : ℝ) (t : ArcParameter) : (F e t).im = (q t).im + b := by
    simp [hFq, hτ]
  have hwedge (e : ℝ) (t : ArcParameter) :
      s * (F e t).re - c * |(F e t).im| = φ t - φ y + s * e := by
    rw [hFre, hFim, hφ]
    field_simp
    ring
  have hmin (t : ArcParameter) : φ y ≤ φ t := hy (mem_univ t)
  have hchain (e : ℝ) : ∀ u v w : ArcParameter, u ≤ v → v ≤ w →
      dist (F e 0) (F e u) + dist (F e u) (F e v) + dist (F e v) (F e w) +
        dist (F e w) (F e 1) ≤ 1 := by
    intro u v w huv hvw
    have hd (u' v' : ArcParameter) : dist (F e u') (F e v') = dist (arc.path u') (arc.path v') :=
      (move_isometry angle (τ e)).dist_eq _ _
    simpa only [hd] using four_chords_le_one arc huv hvw
  have hconj (e : ℝ) : F e 0 = conj (F e 1) := by
    apply Complex.ext
    · rw [Complex.conj_re, hFre, hFre, hqre]
    · rw [Complex.conj_im, hFim, hFim, hb]
      ring
  have hcont (e : ℝ) : Continuous fun t => (F e t).im := by
    simp only [hFim]
    exact (Complex.continuous_im.comp hqc).add continuous_const
  have hy0 : s * (F 0 y).re = c * |(F 0 y).im| := by linarith [hwedge 0 y]
  have hbound := norm_le_of_touch hcs hs.le (hchain 0) (hconj 0) (hcont 0) hy0
  have hwedge0 (t : ArcParameter) : c * |(F 0 t).im| ≤ s * (F 0 t).re := by
    linarith [hwedge 0 t, hmin t]
  by_cases hcase : ∀ t, 1 / 100 ≤ (F 0 t).re
  · exact ⟨angle, τ 0, fun t => ⟨hbound t, hwedge0 t, hcase t⟩⟩
  simp only [not_forall, not_le] at hcase
  obtain ⟨w, hw⟩ := hcase
  refine ⟨angle, τ (1 / 100), fun t => ?_⟩
  change F (1 / 100) t ∈ cutSector c s
  have hshift : F (1 / 100) t = F 0 t + ((1 / 100 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [hFre, Complex.add_re, Complex.ofReal_re]
      ring
    · simp only [hFim, Complex.add_im, Complex.ofReal_im, add_zero]
  have hend : fold (F 0 0) = fold (F 0 1) := by rw [hconj 0, fold_conj]
  have htw : 2 * dist (fold (F 0 t)) (fold (F 0 w)) ≤ 1 := by
    have h := perimeter_le (hchain 0) hend t w w
    rw [dist_self, dist_comm (fold (F 0 w))] at h
    linarith
  have hw_norm : ‖F 0 w‖ ≤ 1 / 100 / c := by
    rw [le_div_iff₀ hc]
    linarith [mul_norm_le_re hcs hc.le hs (hwedge0 w)]
  have ht_norm : ‖F 0 t‖ ≤ 1 / 2 + 1 / 100 / c := by
    have h := norm_sub_norm_le (fold (F 0 t)) (fold (F 0 w))
    rw [← dist_eq_norm, norm_fold, norm_fold] at h
    linarith
  have hre0 : 0 ≤ (F 0 t).re :=
    (mul_nonneg hc.le (norm_nonneg _)).trans (mul_norm_le_re hcs hc.le hs (hwedge0 t))
  refine ⟨?_, ?_, ?_⟩
  · have h : ‖F (1 / 100) t‖ ≤ 1 / 2 + 1 / 100 / c + 1 / 100 := by
      rw [hshift]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans hroom
  · linarith [hwedge (1 / 100) t, hmin t]
  · rw [hshift, Complex.add_re, Complex.ofReal_re]
    linarith

/-- Let `c ^ 2 + s ^ 2 = 1`, `0 < c`, `0 < s`, and `sin θ = s` with `0 ≤ θ ≤ π / 2`. In polar
coordinates `cutSector c s` lies in `[1 / 100, 1 / (2 * s)] × [-θ, θ]`, so its area is at most
`((1 / (2 * s)) ^ 2 - (1 / 100) ^ 2) / 2 * (θ - -θ)`. -/
private theorem volume_cutSector_le {c s θ : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 < c)
    (hs : 0 < s) (hsθ : Real.sin θ = s) (hθ0 : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    volume (cutSector c s) ≤
      ENNReal.ofReal (((1 / (2 * s)) ^ 2 - (1 / 100) ^ 2) / 2) * ENNReal.ofReal (θ - -θ) := by
  have hK : NullMeasurableSet (cutSector c s) volume :=
    (convex_cutSector hc.le hs.le).nullMeasurableSet volume
  have hR : (1 : ℝ) / 100 ≤ 1 / (2 * s) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  set A : Set (ℝ × ℝ) := Icc (1 / 100) (1 / (2 * s)) ×ˢ Icc (-θ) θ with hA
  have hAm : MeasurableSet A := measurableSet_Icc.prod measurableSet_Icc
  have hpoint : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • (cutSector c s).indicator 1 (Complex.polarCoord.symm p) ≤
        A.indicator (fun p => ENNReal.ofReal p.1) p := by
    intro p hp
    by_cases hz : Complex.polarCoord.symm p ∈ cutSector c s
    · set z := Complex.polarCoord.symm p
      have hinv : Complex.polarCoord z = p := Complex.polarCoord.right_inv (by exact hp)
      rw [Complex.polarCoord_apply] at hinv
      obtain ⟨hz1, hz2, hz3⟩ := id hz
      have hnorm : (1 : ℝ) / 100 ≤ ‖z‖ := hz3.trans (Complex.re_le_norm z)
      have hnorm0 : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hnorm
      have him := abs_le.mp (abs_im_le hcs hc.le hs.le hz2)
      have harg : z.arg = Real.arcsin (z.im / ‖z‖) :=
        Complex.arg_of_re_nonneg (le_trans (by norm_num) hz3)
      have hasin : Real.arcsin s = θ := by
        rw [← hsθ, Real.arcsin_sin (by linarith [Real.pi_pos]) hθ]
      have hup : ‖z‖ ≤ 1 / (2 * s) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hlo : -θ ≤ z.arg := by
        rw [harg, ← hasin, ← Real.arcsin_neg]
        apply Real.arcsin_le_arcsin
        rw [le_div_iff₀ hnorm0]
        linarith
      have hhi : z.arg ≤ θ := by
        rw [harg, ← hasin]
        apply Real.arcsin_le_arcsin
        rw [div_le_iff₀ hnorm0]
        linarith
      have hpA : p ∈ A := by
        rw [← hinv, hA]
        exact ⟨⟨hnorm, hup⟩, hlo, hhi⟩
      rw [indicator_of_mem hz, indicator_of_mem hpA]
      simp
    · rw [indicator_of_notMem hz]
      simp
  calc volume (cutSector c s) = ∫⁻ z, (cutSector c s).indicator 1 z := by
        rw [lintegral_indicator₀ hK, ← setLIntegral_one]
        rfl
    _ = ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • (cutSector c s).indicator 1 (Complex.polarCoord.symm p) :=
        (Complex.lintegral_comp_polarCoord_symm _).symm
    _ ≤ ∫⁻ p in polarCoord.target, A.indicator (fun p => ENNReal.ofReal p.1) p :=
        setLIntegral_mono' polarCoord.open_target.measurableSet hpoint
    _ ≤ ∫⁻ p, A.indicator (fun p => ENNReal.ofReal p.1) p := setLIntegral_le_lintegral _ _
    _ = ∫⁻ p in A, ENNReal.ofReal p.1 := lintegral_indicator hAm _
    _ = (∫⁻ x in Icc (1 / 100) (1 / (2 * s)), ENNReal.ofReal x) * volume (Icc (-θ) θ) := by
        rw [Measure.volume_eq_prod, hA, ← Measure.prod_restrict]
        have h := lintegral_prod_mul (μ := volume.restrict (Icc (1 / 100) (1 / (2 * s))))
          (ν := volume.restrict (Icc (-θ) θ)) (f := fun x => ENNReal.ofReal x)
          (g := fun _ => 1) ENNReal.measurable_ofReal.aemeasurable aemeasurable_const
        simpa using h
    _ = ENNReal.ofReal (((1 / (2 * s)) ^ 2 - (1 / 100) ^ 2) / 2) * ENNReal.ofReal (θ - -θ) := by
        rw [Real.volume_Icc, ← ofReal_integral_eq_lintegral_ofReal
          (Continuous.integrableOn_Icc (f := fun x : ℝ => x) continuous_id)
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
              exact le_trans (by norm_num) hx.1),
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR, integral_id]

/-- The square of `sin (3π/8)` is `(2 + √2) / 4`. -/
private theorem sin_three_pi_div_eight_sq : Real.sin (3 * Real.pi / 8) ^ 2 = (2 + √2) / 4 := by
  rw [show 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 by ring, Real.sin_pi_div_two_sub,
    Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]
  norm_num

/-- **The convex worm cover constant is at most 0.34501.** A unit arc is a continuous
curve $\gamma : [0, 1] \to \mathbb{C}$ of length exactly $1$. The convex worm cover constant,
the infimum of the areas of the nonempty convex sets $\Omega \subseteq \mathbb{C}$ that contain,
for every unit arc $\gamma$, the image of $\gamma$ under some rotation followed by a translation,
is at most $0.34501$.

Source: Optimization Problems, constant 13a, closed claim `upperBoundWetzel1973`.
-/
theorem upperBoundWetzel1973_holds : upperBoundWetzel1973 := by
  set θ := 3 * Real.pi / 8 with hθ
  set s := Real.sin θ
  set c := Real.cos θ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ2 : θ ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hs : 0 < s := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < c :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs2 : s ^ 2 = (2 + √2) / 4 := sin_three_pi_div_eight_sq
  have hsqrt_lo : (1.4142 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsqrt_hi : √2 < (1.4143 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs_hi : s ≤ 0.924 := by nlinarith
  have hc_lo : (0.38 : ℝ) ≤ c := by nlinarith
  have hroom : 2 * s * (1 / 2 + 1 / 100 / c + 1 / 100) ≤ 1 := by
    have h : 1 / 100 / c ≤ 1 / 100 / 0.38 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc_lo
    nlinarith
  have hcover := cutSector_covers hcs hc hs hroom
  have hvol := volume_cutSector_le hcs hc hs rfl hθ0 hθ2
  have hX : (1 / (2 * s)) ^ 2 = 1 / (2 + √2) := by
    rw [div_pow, one_pow, mul_pow, hs2]
    ring
  have hX_hi : 1 / (2 + √2) ≤ 1 / 3.4142 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hX_lo : 1 / 3.4143 ≤ 1 / (2 + √2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hT : θ - -θ ≤ 3 * 3.1416 / 4 := by linarith [Real.pi_lt_d4]
  have hT0 : 0 ≤ θ - -θ := by linarith
  refine convexUpperBound_of_cover (by norm_num) ⟨cutSector c s,
    ⟨hcover.nonempty, convex_cutSector hc.le hs.le, hcover⟩, hvol.trans ?_⟩
  rw [← ENNReal.ofReal_mul (by rw [hX]; nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  rw [hX]
  calc (1 / (2 + √2) - (1 / 100) ^ 2) / 2 * (θ - -θ)
      ≤ (1 / 3.4142 - (1 / 100) ^ 2) / 2 * (3 * 3.1416 / 4) :=
        mul_le_mul (by linarith) hT hT0 (by norm_num)
    _ ≤ 34501 / 100000 := by norm_num

end MoserConvexWormCoverConstant
