/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Boundary equilibria of the coupled logistic predator–prey map

The two coordinate axes are invariant. The eigenvalues below are obtained from the actual
coordinate derivatives. The fixed-point branches and their multipliers distinguish a crossing
at `+1` from a spectral candidate for a flip at `-1`. A transverse multiplier of `-1` does not,
by itself, give a nondegenerate period-doubling bifurcation.
-/

@[expose] public section

namespace CoupledLogisticPredatorPrey

/-- For real coefficients `a, b, c, d` and state `(x,y)`, one step is
`(a x (1-x) - c x y, b y (1-y) + d x y)`. The polynomial is defined on the full plane.

Sources: Al-Kaff, El-Metwally, Elsadany and Elabbasy, Scientific Reports 14 (2024), 16118,
equation (1), https://doi.org/10.1038/s41598-024-62439-8. -/
noncomputable def step (a b c d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (a * p.1 * (1 - p.1) - c * p.1 * p.2, b * p.2 * (1 - p.2) + d * p.1 * p.2)

private theorem logistic_fixed_iff {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    r * x * (1 - x) = x ↔ x = 0 ∨ x = (r - 1) / r := by
  rw [eq_div_iff hr]
  constructor
  · intro h
    have : x * (x * r - (r - 1)) = 0 := by linarith only [h]
    simpa only [mul_eq_zero, sub_eq_zero] using this
  · rintro (rfl | h)
    · ring
    · nlinarith only [congrArg (x * ·) h]

/-- For nonzero real growth rates `a, b` and arbitrary real couplings `c, d`, the fixed points
on the coordinate axes of the real plane are precisely the origin, `((a-1)/a,0)` and
`(0,(b-1)/b)`. The list allows coincident points and negative coordinates.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, fixed points preceding (2);
exhaustiveness on the real axes follows from (1). -/
theorem boundary_fixed_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c d x y : ℝ) :
    ((x = 0 ∨ y = 0) ∧ Function.IsFixedPt (step a b c d) (x, y)) ↔
      (x, y) = (0, 0) ∨ (x, y) = ((a - 1) / a, 0) ∨ (x, y) = (0, (b - 1) / b) := by
  simp only [Prod.mk.injEq, Function.IsFixedPt, step]
  constructor
  · rintro ⟨(rfl | rfl), hx, hy⟩
    · have h := (logistic_fixed_iff hb y).mp (by simpa using hy)
      tauto
    · have h := (logistic_fixed_iff ha x).mp (by simpa using hx)
      tauto
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · simp [logistic_fixed_iff ha]
    · simp [logistic_fixed_iff hb]

/-- For real `a, b, c, d, x, y`, the Jacobian of one step at `(x,y)` has the two
coordinate derivatives of the prey update in its first row and of the predator update in its
second row; its columns are in prey, predator order.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, equations (2)–(3). -/
noncomputable def jacobian (a b c d x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![deriv (fun t => (step a b c d (t, y)).1) x, deriv (fun t => (step a b c d (x, t)).1) y;
     deriv (fun t => (step a b c d (t, y)).2) x, deriv (fun t => (step a b c d (x, t)).2) y]

/-- For arbitrary real parameters and coordinates, the two rows of the Jacobian are
`(a(1-2x)-cy, -cx)` and `(dy, b(1-2y)+dx)`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, equation (3). -/
theorem jacobian_eq (a b c d x y : ℝ) :
    jacobian a b c d x y =
      !![a * (1 - 2 * x) - c * y, -(c * x); d * y, b * (1 - 2 * y) + d * x] := by
  have hx := hasDerivAt_id' x
  have hy := hasDerivAt_id' y
  have hxx := (((hx.const_mul a).mul (hx.const_sub 1)).sub ((hx.const_mul c).mul_const y)).deriv
  have hxy := ((hasDerivAt_const y (a * x * (1 - x))).sub (hy.const_mul (c * x))).deriv
  have hyx := ((hasDerivAt_const x (b * y * (1 - y))).add ((hx.const_mul d).mul_const y)).deriv
  have hyy := (((hy.const_mul b).mul (hy.const_sub 1)).add (hy.const_mul (d * x))).deriv
  unfold jacobian step
  dsimp only
  change deriv (fun t => a * t * (1 - t) - c * t * y) x = _ at hxx
  change deriv (fun t => a * x * (1 - x) - c * x * t) y = _ at hxy
  change deriv (fun t => b * y * (1 - y) + d * t * y) x = _ at hyx
  change deriv (fun t => b * t * (1 - t) + d * x * t) y = _ at hyy
  rw [hxx, hxy, hyx, hyy]
  have e₁ : a * 1 * (1 - x) + a * x * -1 - c * 1 * y = a * (1 - 2 * x) - c * y := by ring
  have e₂ : b * 1 * (1 - y) + b * y * -1 + d * x * 1 = b * (1 - 2 * y) + d * x := by ring
  rw [e₁, e₂]
  simp

private theorem charpoly_eval (a b c d x y r : ℝ) :
    (jacobian a b c d x y).charpoly.eval r =
      (r - (a * (1 - 2 * x) - c * y)) * (r - (b * (1 - 2 * y) + d * x)) + c * x * d * y := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_two, jacobian_eq]
  simp [Matrix.scalar_apply]
  ring

/-- For arbitrary real parameters, the real spectrum at the origin is exactly `{a,b}`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorem 1, equation (5). -/
theorem spectrum_origin (a b c d r : ℝ) :
    r ∈ spectrum ℝ (jacobian a b c d 0 0) ↔ r = a ∨ r = b := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_eval]
  simp [sub_eq_zero]

/-- At the origin, for positive `a,b` and arbitrary real `c,d`, the real multipliers are all
inside the unit circle iff both growth rates are below one; all are outside iff both are above
one. A multiplier has modulus one iff either growth rate is one, and multipliers occur on
opposite sides in modulus iff the two growth rates straddle one strictly.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Definition 1 and Theorem 1. -/
theorem origin_classification {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    let S := spectrum ℝ (jacobian a b c d 0 0)
    ((∀ r ∈ S, |r| < 1) ↔ a < 1 ∧ b < 1) ∧
    ((∀ r ∈ S, 1 < |r|) ↔ 1 < a ∧ 1 < b) ∧
    ((∃ r ∈ S, |r| = 1) ↔ a = 1 ∨ b = 1) ∧
    (((∃ r ∈ S, |r| < 1) ∧ ∃ r ∈ S, 1 < |r|) ↔ (a < 1 ∧ 1 < b) ∨ (b < 1 ∧ 1 < a)) := by
  dsimp only
  have hs : spectrum ℝ (jacobian a b c d 0 0) = {a, b} := by
    ext r
    exact spectrum_origin a b c d r
  rw [hs]
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton, Set.exists_mem_insert,
    Set.exists_mem_singleton, abs_of_pos ha, abs_of_pos hb]
  grind

private theorem axis_spectrum {r s u v : ℝ} (hr : r ≠ 0) (t : ℝ) :
    (jacobian r s u v ((r - 1) / r) 0).charpoly.eval t =
      (t - (2 - r)) * (t - (s + v * ((r - 1) / r))) := by
  rw [charpoly_eval]
  field_simp
  ring

private theorem other_axis_spectrum {r s u v : ℝ} (hs : s ≠ 0) (t : ℝ) :
    (jacobian r s u v 0 ((s - 1) / s)).charpoly.eval t =
      (t - (r - u * ((s - 1) / s))) * (t - (2 - s)) := by
  rw [charpoly_eval]
  field_simp
  ring

/-- For `a ≠ 0` and arbitrary real `b,c,d`, the eigenvalues at `((a-1)/a,0)` are exactly
`2-a` and `b+d(a-1)/a`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, proof of Theorem 2. -/
theorem spectrum_predatorFree {a : ℝ} (ha : a ≠ 0) (b c d r : ℝ) :
    r ∈ spectrum ℝ (jacobian a b c d ((a - 1) / a) 0) ↔ r = 2 - a ∨ r = b + d * ((a - 1) / a) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, axis_spectrum ha]
  simp only [mul_eq_zero, sub_eq_zero]

/-- For `b ≠ 0` and arbitrary real `a,c,d`, the eigenvalues at `(0,(b-1)/b)` are exactly
`a-c(b-1)/b` and `2-b`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, proof of Theorem 3. -/
theorem spectrum_preyFree {b : ℝ} (hb : b ≠ 0) (a c d r : ℝ) :
    r ∈ spectrum ℝ (jacobian a b c d 0 ((b - 1) / b)) ↔ r = a - c * ((b - 1) / b) ∨ r = 2 - b := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, other_axis_spectrum hb]
  simp only [mul_eq_zero, sub_eq_zero]

/-- For `a>1`, `b,d>0`, and arbitrary real `c`, the predator-free point is a spectral sink
iff `a<3` and `b<(a+d-ad)/a`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Definition 1 and the Jacobian in the
proof of Theorem 2; the equivalence is derived here from its eigenvalues. -/
theorem predatorFree_sink_iff {a b d : ℝ} (ha : 1 < a) (hb : 0 < b) (hd : 0 < d) (c : ℝ) :
    (∀ r ∈ spectrum ℝ (jacobian a b c d ((a - 1) / a) 0), |r| < 1) ↔
      a < 3 ∧ b < (a + d - a * d) / a := by
  have hp : 0 < a := by linarith
  have hq : 0 < b + d * ((a - 1) / a) := add_pos hb (mul_pos hd (div_pos (sub_pos.mpr ha) hp))
  have eqn : b + d * ((a - 1) / a) = (a * b + d * (a - 1)) / a := by field_simp
  simp only [spectrum_predatorFree hp.ne', or_imp, forall_and, forall_eq, abs_of_pos hq]
  rw [abs_lt, eqn, div_lt_iff₀ hp, lt_div_iff₀ hp]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> (try constructor) <;> linarith

/-- For real `a,b,d` with `a ≠ 0` and any prescribed transverse multiplier `r`, the
predator-free eigenvalue `b+d(a-1)/a` equals `r` exactly at `b=(ar+d-ad)/a`.
In particular `r=1,-1` give the transcritical and flip spectral thresholds, respectively.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorems 7–8;
the identity for arbitrary `r` follows from the Jacobian. -/
theorem predatorFree_transverse_iff {a : ℝ} (ha : a ≠ 0) (b d r : ℝ) :
    b + d * ((a - 1) / a) = r ↔ b = (a * r + d - a * d) / a := by
  field_simp
  constructor <;> intro h <;> linarith

/-- For real `a,b,c` with `b ≠ 0` and any prescribed transverse multiplier `r`, the
prey-free eigenvalue `a-c(b-1)/b` equals `r` exactly at `a=(bc+br-c)/b`.
In particular `r=1,-1` give the transcritical and flip spectral thresholds, respectively.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorems 9–10;
the identity for arbitrary `r` follows from the Jacobian. -/
theorem preyFree_transverse_iff {b : ℝ} (hb : b ≠ 0) (a c r : ℝ) :
    a - c * ((b - 1) / b) = r ↔ a = (b * c + b * r - c) / b := by
  field_simp
  constructor <;> intro h <;> linarith

/-- If `a>1` and `d>0`, the putative transverse flip value `(d-a-ad)/a` on the
predator-free branch is strictly negative. In particular it is unavailable for positive `b`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorem 8;
the sign restriction is derived here. -/
theorem predatorFree_flip_threshold_neg {a d : ℝ} (ha : 1 < a) (hd : 0 < d) :
    (d - a - a * d) / a < 0 := by
  apply div_neg_of_neg_of_pos _ (by linarith)
  nlinarith only [mul_pos (sub_pos.mpr ha) hd, ha]

/-- For real parameters, the continuation of the coexistence branch has coordinates
`((ab-bc-b+c)/(ab+cd), (ab+ad-a-d)/(ab+cd))`. Its coordinates may have either
sign. Division is totalized to zero if the denominator is zero.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, fixed point `p₃` preceding (2). -/
noncomputable def coexistence (a b c d : ℝ) : ℝ × ℝ :=
  ((a * b - b * c - b + c) / (a * b + c * d), (a * b + a * d - a - d) / (a * b + c * d))

private theorem branch_relations {a b c d : ℝ} (h : a * b + c * d ≠ 0) :
    let p := coexistence a b c d
    a * p.1 + c * p.2 = a - 1 ∧ b * p.2 - d * p.1 = b - 1 := by
  dsimp [coexistence]
  constructor
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff h]
    ring
  · rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff h]
    ring

/-- For `ab+cd ≠ 0`, the continuation of the coexistence branch is fixed. For nonzero
`a` and `b`, its predator coordinate is `a(b-(a+d-ad)/a)/(ab+cd)` and its prey coordinate
is `b(a-(bc+b-c)/b)/(ab+cd)`. Thus at positive parameters each coordinate crosses its axis
with the sign of the corresponding parameter displacement.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, (1) and Theorems 7 and 9;
the factorizations are derived here. -/
theorem coexistence_crossings {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a * b + c * d ≠ 0) :
    let p := coexistence a b c d
    Function.IsFixedPt (step a b c d) p ∧
    p.2 = a * (b - (a + d - a * d) / a) / (a * b + c * d) ∧
    p.1 = b * (a - (b * c + b - c) / b) / (a * b + c * d) := by
  obtain ⟨hx, hy⟩ := branch_relations h
  refine ⟨Prod.ext ?_ ?_, ?_, ?_⟩
  · change a * _ * (1 - _) - c * _ * _ = _
    nlinarith only [congrArg ((coexistence a b c d).1 * ·) hx]
  · change b * _ * (1 - _) + d * _ * _ = _
    nlinarith only [congrArg ((coexistence a b c d).2 * ·) hy]
  all_goals dsimp [coexistence]; field_simp; ring

/-- For `ab+cd ≠ 0`, the characteristic polynomial at the continued coexistence equilibrium
`(x,y)` takes the value `(ab+cd)xy` at one. At a boundary collision this vanishes; near a
positive axial equilibrium its sign changes as the missing population crosses zero.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, (3)–(4) and Theorems 7 and 9;
the factorization is derived here from the fixed-point equations. -/
theorem charpoly_one_coexistence {a b c d : ℝ} (h : a * b + c * d ≠ 0) :
    let p := coexistence a b c d
    (jacobian a b c d p.1 p.2).charpoly.eval 1 = (a * b + c * d) * p.1 * p.2 := by
  obtain ⟨hx, hy⟩ := branch_relations h
  dsimp only
  rw [charpoly_eval]
  set p := coexistence a b c d
  have ex : 1 - (a * (1 - 2 * p.1) - c * p.2) = a * p.1 := by linarith only [hx]
  have ey : 1 - (b * (1 - 2 * p.2) + d * p.1) = b * p.2 := by linarith only [hy]
  rw [ex, ey]
  ring

/-- For real `a,b,c,d` with `a,b ≠ 0`, the values at one of the predator-free and prey-free
characteristic polynomials are `(a-1)((a+d-ad)/a-b)` and `(b-1)((bc+b-c)/b-a)` respectively.
These have opposite crossing orientation to the coexistence branch at a positive axial collision.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorems 7 and 9;
the two signs are derived here from the displayed Jacobians. -/
theorem charpoly_one_axes {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (c d : ℝ) :
    (jacobian a b c d ((a - 1) / a) 0).charpoly.eval 1 = (a - 1) * ((a + d - a * d) / a - b) ∧
    (jacobian a b c d 0 ((b - 1) / b)).charpoly.eval 1 = (b - 1) * ((b * c + b - c) / b - a) := by
  rw [axis_spectrum ha, other_axis_spectrum hb]
  constructor <;> field_simp <;> ring

/-- For `a,b,ab+cd ≠ 0`, let `p` be the continued coexistence fixed point. Its characteristic
polynomial at `1` times that of the predator-free equilibrium is
`-a(a-1)pₓ(b-b₀)²`, where `b₀=(a+d-ad)/a`; the analogous product for the prey-free
equilibrium is `-b(b-1)pᵧ(a-a₀)²`, where `a₀=(bc+b-c)/b`. In particular, off the collision
the signs are strictly opposite on the first branch when `a>1, pₓ>0`, and on the second
when `b>1, pᵧ>0`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorems 7 and 9;
the exact crossing identities are derived here from (1) and (3). -/
theorem transcritical_exchange {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * b + c * d ≠ 0) :
    let p := coexistence a b c d
    let χ := (jacobian a b c d p.1 p.2).charpoly.eval 1
    (jacobian a b c d ((a - 1) / a) 0).charpoly.eval 1 * χ =
      -(a * (a - 1) * p.1) * (b - (a + d - a * d) / a) ^ 2 ∧
    (jacobian a b c d 0 ((b - 1) / b)).charpoly.eval 1 * χ =
      -(b * (b - 1) * p.2) * (a - (b * c + b - c) / b) ^ 2 := by
  obtain ⟨_, hy, hx⟩ := coexistence_crossings ha hb h
  obtain ⟨h₁, h₂⟩ := charpoly_one_axes ha hb c d
  dsimp only
  rw [h₁, h₂, charpoly_one_coexistence h]
  constructor
  · linear_combination (a - 1) * ((a + d - a * d) / a - b) * (coexistence a b c d).1 *
      (eq_div_iff h).mp hy
  · linear_combination (b - 1) * ((b * c + b - c) / b - a) * (coexistence a b c d).2 *
      (eq_div_iff h).mp hx

open Filter Topology

-- The root near 1 of u² + s(t)u + k(t)(t-t₀) = 0, where u = λ-1.
-- Rationalization avoids differentiating s and k: the factor multiplying t-t₀ tends to 1.
private theorem crossing_root {s k : ℝ → ℝ} {t : ℝ} (hs : ContinuousAt s t)
    (hk : ContinuousAt k t) (h₀ : s t ≠ 0) (hks : k t = s t) :
    ∃ e : ℝ → ℝ, e t = 1 ∧ HasDerivAt e (-1) t ∧ ∀ᶠ u in 𝓝 t,
      (e u - 1) ^ 2 + s u * (e u - 1) + k u * (u - t) = 0 ∧ 0 < e u ∧
      (e u < 1 ↔ t < u) ∧ (1 < e u ↔ u < t) := by
  let D := fun u => s u ^ 2 - 4 * k u * (u - t)
  let j : ℝ := if 0 < s t then 1 else -1
  let w := fun u => j * Real.sqrt (D u)
  have hD : ContinuousAt D t := by dsimp [D]; fun_prop
  have hw : ContinuousAt w t := by dsimp [w]; fun_prop
  have hD₀ : D t = s t ^ 2 := by simp [D]
  have hj : j ^ 2 = 1 := by dsimp [j]; split <;> norm_num
  have hw₀ : w t = s t := by
    dsimp only [w]
    rw [hD₀, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne h₀ with hn | hp
    · simp [j, not_lt.mpr hn.le, abs_of_neg hn]
    · simp [j, hp, abs_of_pos hp]
  have hn : s t + w t ≠ 0 := by rw [hw₀]; intro h; exact h₀ (by linarith)
  let v := fun u => 2 * k u / (s u + w u)
  have hv : ContinuousAt v t := ((continuousAt_const.mul hk).div (hs.add hw) hn)
  have hv₀ : v t = 1 := by
    apply (div_eq_iff hn).2
    rw [hks, hw₀]
    ring
  let e := fun u => 1 - (u - t) * v u
  have he₀ : e t = 1 := by simp [e]
  have he : HasDerivAt e (-1) t := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hl : Tendsto (fun u => -v u) (𝓝[≠] t) (𝓝 (-1)) := by
      rw [← hv₀]
      exact hv.neg.tendsto.mono_left nhdsWithin_le_nhds
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ t)
    rw [slope_def_field, he₀, eq_div_iff (sub_ne_zero.mpr hu)]
    dsimp only [e]
    ring
  refine ⟨e, he₀, he, ?_⟩
  have hDpos := hD.tendsto.eventually_const_lt (hD₀ ▸ sq_pos_of_ne_zero h₀)
  have hvpos := hv.tendsto.eventually_const_lt (hv₀ ▸ zero_lt_one)
  have hepos := he.continuousAt.tendsto.eventually_const_lt (he₀ ▸ zero_lt_one)
  filter_upwards [hDpos, hvpos, hepos, (hs.add hw).eventually_ne hn] with u hd hvu heu hden
  change s u + w u ≠ 0 at hden
  have hw₂ : w u ^ 2 = D u := by
    dsimp only [w]
    rw [mul_pow, hj, one_mul, Real.sq_sqrt hd.le]
  have hroot : e u = 1 + (w u - s u) / 2 := by
    change 1 - (u - t) * (2 * k u / (s u + w u)) = _
    have hf : (2 * k u * (u - t)) / (s u + w u) = (s u - w u) / 2 := by
      apply (div_eq_iff hden).2
      dsimp only [D] at hw₂
      linarith only [hw₂]
    calc
      _ = 1 - (2 * k u * (u - t)) / (s u + w u) := by ring
      _ = _ := by rw [hf]; ring
  refine ⟨?_, heu, ?_, ?_⟩
  · rw [hroot]
    dsimp only [D] at hw₂
    linarith only [hw₂]
  · change 1 - (u - t) * v u < 1 ↔ _
    rw [sub_lt_self_iff, mul_pos_iff_of_pos_right hvu, sub_pos]
  · change 1 < 1 - (u - t) * v u ↔ _
    calc
      _ ↔ (u - t) * v u < 0 := by constructor <;> intro h <;> linarith
      _ ↔ u < t := by
        constructor
        · intro h
          by_contra! h'
          exact (not_lt_of_ge (mul_nonneg (sub_nonneg.mpr h') hvu.le)) h
        · intro h
          exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hvu

private theorem equilibrium_charpoly {a b c d : ℝ} (h : a * b + c * d ≠ 0) (r : ℝ) :
    let p := coexistence a b c d
    (jacobian a b c d p.1 p.2).charpoly.eval r = (r - 1) ^ 2 +
      (a * p.1 + b * p.2) * (r - 1) + (a * b + c * d) * p.1 * p.2 := by
  obtain ⟨hx, hy⟩ := branch_relations h
  dsimp only
  rw [charpoly_eval]
  set p := coexistence a b c d
  have ex : r - (a * (1 - 2 * p.1) - c * p.2) = r - 1 + a * p.1 := by linarith only [hx]
  have ey : r - (b * (1 - 2 * p.2) + d * p.1) = r - 1 + b * p.2 := by linarith only [hy]
  rw [ex, ey]
  ring

/-- For nonzero `a ≠ 1`, let `t=(a+d-ad)/a`. If `at+cd ≠ 0`, the continued coexistence
fixed point at `b=t` is the predator-free fixed point. It has a real multiplier branch `e(b)`
with `e(t)=1` and derivative `-1` at `t`; locally this multiplier is positive and is inside
the unit circle exactly when `b>t`, outside exactly when `b<t`. The predator-free transverse
multiplier `b+d(a-1)/a` crosses in the opposite direction, with slope `+1`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorem 7; the critical
multiplier slope and exchange on the two explicit fixed branches are derived here. -/
theorem predatorFree_transcritical {a c d : ℝ} (ha : a ≠ 0) (ha₁ : a ≠ 1)
    (hD : a * ((a + d - a * d) / a) + c * d ≠ 0) :
    let t := (a + d - a * d) / a
    let p := fun b => coexistence a b c d
    p t = ((a - 1) / a, 0) ∧ ∃ e : ℝ → ℝ, e t = 1 ∧ HasDerivAt e (-1) t ∧
      ∀ᶠ b in 𝓝 t, e b ∈ spectrum ℝ (jacobian a b c d (p b).1 (p b).2) ∧
        0 < e b ∧ (e b < 1 ↔ t < b) ∧ (1 < e b ↔ b < t) := by
  intro t p
  let D := fun b : ℝ => a * b + c * d
  have hc : ContinuousAt p t := by dsimp [p, coexistence]; fun_prop (disch := exact hD)
  have hden : ContinuousAt D t := by dsimp [D]; fun_prop
  have hform (b : ℝ) (hb : D b ≠ 0) : (p b).2 * D b = a * (b - t) := by
    change (_ / (a * b + c * d)) * (a * b + c * d) = _
    rw [div_mul_cancel₀ _ hb]
    dsimp [t]
    field_simp
    ring
  have hy : (p t).2 = 0 := by
    exact (mul_eq_zero.mp (show _ * D t = 0 by simpa using hform t hD)).resolve_right hD
  have hrel : a * (p t).1 + c * (p t).2 = a - 1 := (branch_relations hD).1
  have hx : a * (p t).1 = a - 1 := by simpa [hy] using hrel
  refine ⟨Prod.ext ((eq_div_iff ha).2 (by linarith only [hx])) hy, ?_⟩
  let s := fun b => a * (p b).1 + b * (p b).2
  let k := fun b => a * (p b).1
  have hs : ContinuousAt s t := by dsimp [s]; fun_prop
  have hk : ContinuousAt k t := by dsimp [k]; fun_prop
  have hs₀ : s t = a - 1 := by dsimp [s]; rw [hy, mul_zero, add_zero, hx]
  obtain ⟨e, he, he', heq⟩ := crossing_root hs hk (hs₀ ▸ sub_ne_zero.mpr ha₁)
    (by dsimp [s, k]; rw [hy, mul_zero, add_zero])
  refine ⟨e, he, he', ?_⟩
  filter_upwards [heq, hden.eventually_ne hD] with b h hb
  refine ⟨?_, h.2⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, equilibrium_charpoly hb]
  dsimp only [s, k] at h
  linarith only [h.1, congrArg ((p b).1 * ·) (hform b hb)]

/-- For nonzero `b ≠ 1`, let `t=(bc+b-c)/b`. If `tb+cd ≠ 0`, the continued coexistence
fixed point at `a=t` is the prey-free fixed point. It has a real multiplier branch `e(a)`
with `e(t)=1` and derivative `-1` at `t`; locally this multiplier is positive and is inside
the unit circle exactly when `a>t`, outside exactly when `a<t`. The prey-free transverse
multiplier `a-c(b-1)/b` crosses in the opposite direction, with slope `+1`.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorem 9; the critical
multiplier slope and exchange on the two explicit fixed branches are derived here. -/
theorem preyFree_transcritical {b c d : ℝ} (hb : b ≠ 0) (hb₁ : b ≠ 1)
    (hD : ((b * c + b - c) / b) * b + c * d ≠ 0) :
    let t := (b * c + b - c) / b
    let p := fun a => coexistence a b c d
    p t = (0, (b - 1) / b) ∧ ∃ e : ℝ → ℝ, e t = 1 ∧ HasDerivAt e (-1) t ∧
      ∀ᶠ a in 𝓝 t, e a ∈ spectrum ℝ (jacobian a b c d (p a).1 (p a).2) ∧
        0 < e a ∧ (e a < 1 ↔ t < a) ∧ (1 < e a ↔ a < t) := by
  intro t p
  let D := fun a : ℝ => a * b + c * d
  have hc : ContinuousAt p t := by dsimp [p, coexistence]; fun_prop (disch := exact hD)
  have hden : ContinuousAt D t := by dsimp [D]; fun_prop
  have hform (a : ℝ) (ha : D a ≠ 0) : (p a).1 * D a = b * (a - t) := by
    change (_ / (a * b + c * d)) * (a * b + c * d) = _
    rw [div_mul_cancel₀ _ ha]
    dsimp [t]
    field_simp
    ring
  have hx : (p t).1 = 0 := by
    exact (mul_eq_zero.mp (show _ * D t = 0 by simpa using hform t hD)).resolve_right hD
  have hrel : b * (p t).2 - d * (p t).1 = b - 1 := (branch_relations hD).2
  have hy : b * (p t).2 = b - 1 := by simpa [hx] using hrel
  refine ⟨Prod.ext hx ((eq_div_iff hb).2 (by linarith only [hy])), ?_⟩
  let s := fun a => a * (p a).1 + b * (p a).2
  let k := fun a => b * (p a).2
  have hs : ContinuousAt s t := by dsimp [s]; fun_prop
  have hk : ContinuousAt k t := by dsimp [k]; fun_prop
  have hs₀ : s t = b - 1 := by dsimp [s]; rw [hx, mul_zero, zero_add, hy]
  obtain ⟨e, he, he', heq⟩ := crossing_root hs hk (hs₀ ▸ sub_ne_zero.mpr hb₁)
    (by dsimp [s, k]; rw [hx, mul_zero, zero_add])
  refine ⟨e, he, he', ?_⟩
  filter_upwards [heq, hden.eventually_ne hD] with a h ha
  refine ⟨?_, h.2⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, equilibrium_charpoly ha]
  dsimp only [s, k] at h
  linarith only [h.1, congrArg ((p a).2 * ·) (hform a ha)]

/-- For `0<a<3`, on the invariant predator-free axis the fixed branches `0` and `(a-1)/a`
coincide exactly at `a=1`; for `a<1` the zero branch has multiplier inside and the axial
branch outside the unit circle, and for `1<a` the inequalities reverse.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, Theorem 5;
the crossing and the exchange along the invariant axis follow directly from (1). -/
theorem origin_axis_exchange {a : ℝ} (ha : 0 < a) (ha' : a < 3) :
    (((a - 1) / a = 0) ↔ a = 1) ∧
    (a < 1 → |a| < 1 ∧ 1 < |2 - a|) ∧ (1 < a → 1 < |a| ∧ |2 - a| < 1) := by
  rw [abs_of_pos ha]
  refine ⟨by simp [ha.ne', sub_eq_zero], ?_, ?_⟩
  · intro h
    rw [abs_of_pos (by linarith : 0 < 2 - a)]
    exact ⟨h, by linarith⟩
  · intro h
    exact ⟨h, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- At `(a,b,c,d)=(7/2,3/2,27/2,7/2)` the prey-free transverse multiplier is `-1`.
For every real `x`, the quadratic graph `H(x)=1/3-7x/9+98x²/27` is invariant through order
two: its one-step vertical defect has a factor `x³`. On that graph the first component of the
second iterate differs from `x` by a multiple of `x⁴`, with the explicit polynomial below.
In particular the cubic flip coefficient vanishes at these positive parameters.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, (1) and the threshold of Theorem 10;
the example and polynomial identities are derived here. -/
theorem preyFree_degenerate_flip (x : ℝ) :
    let F := step (7 / 2) (3 / 2) (27 / 2) (7 / 2)
    let H := fun t : ℝ => 1 / 3 - 7 / 9 * t + 98 / 27 * t ^ 2
    let q := F (x, H x)
    (-1 : ℝ) ∈ spectrum ℝ (jacobian (7 / 2) (3 / 2) (27 / 2) (7 / 2) 0 (1 / 3)) ∧
    q.2 - H q.1 =
      x ^ 3 * (2744 / 81 - 134456 / 243 * x + 67228 / 27 * x ^ 2 - 235298 / 27 * x ^ 3) ∧
    (F q).1 - x = x ^ 4 * (1372 / 3 - 9604 / 9 * x + 67228 / 9 * x ^ 2 - 117649 / 9 * x ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 / 3 : ℝ) = (3 / 2 - 1) / (3 / 2) by norm_num, spectrum_preyFree (by norm_num)]
    norm_num
  all_goals dsimp [step]; ring

private theorem logistic_second_sub (r t : ℝ) :
    let f := fun z : ℝ => r * z * (1 - z)
    f (f t) - t = (f t - t) * (r ^ 2 * t ^ 2 - r * (r + 1) * t + r + 1) := by
  dsimp
  ring

private theorem logistic_twoCycle_iff {r : ℝ} (hr : 0 < r) :
    (∃ x : ℝ, r * (r * x * (1 - x)) * (1 - r * x * (1 - x)) = x ∧
      r * x * (1 - x) ≠ x) ↔ 3 < r := by
  constructor
  · rintro ⟨x, h₂, h₁⟩
    have hf := logistic_second_sub r x
    dsimp only at hf
    rw [h₂, sub_self] at hf
    have hQ := (mul_eq_zero.mp hf.symm).resolve_left (sub_ne_zero.mpr h₁)
    have he : (2 * r * x - (r + 1)) ^ 2 = (r - 3) * (r + 1) := by linarith only [hQ]
    have hr' : 3 ≤ r := by
      by_contra! h
      nlinarith only [he, sq_nonneg (2 * r * x - (r + 1)),
        mul_neg_of_neg_of_pos (sub_neg.mpr h) (by linarith : 0 < r + 1)]
    refine lt_of_le_of_ne hr' ?_
    rintro rfl
    norm_num at he
    have hx : x = 2 / 3 := by linarith
    exact h₁ (by rw [hx]; norm_num)
  · intro h
    let u := Real.sqrt ((r - 3) * (r + 1))
    have hD : 0 < (r - 3) * (r + 1) := mul_pos (sub_pos.mpr h) (by linarith)
    have hu : 0 < u := Real.sqrt_pos.mpr hD
    have hu₂ : u ^ 2 = (r - 3) * (r + 1) := Real.sq_sqrt hD.le
    let x := (r + 1 + u) / (2 * r)
    let y := (r + 1 - u) / (2 * r)
    have hx : 2 * r * x = r + 1 + u := by dsimp [x]; field_simp
    have hy : 2 * r * y = r + 1 - u := by dsimp [y]; field_simp
    have swap (s t v : ℝ) (hs : 2 * r * s = r + 1 + v) (ht : 2 * r * t = r + 1 - v)
        (hv : v ^ 2 = (r - 3) * (r + 1)) : r * s * (1 - s) = t := by
      apply mul_left_cancel₀ (by positivity : 4 * r ≠ 0)
      calc
        4 * r * (r * s * (1 - s)) = (2 * r * s) * (2 * r - 2 * r * s) := by ring
        _ = 2 * (r + 1 - v) := by rw [hs]; linarith only [hv]
        _ = 4 * r * t := by linarith only [ht]
    have hxy := swap x y u hx hy hu₂
    refine ⟨x, ?_, ?_⟩
    · rw [hxy]
      exact swap y x (-u) (by linarith only [hy]) (by linarith only [hx]) (by simpa using hu₂)
    · rw [hxy]
      intro he
      rw [he] at hy
      linarith

/-- For positive growth rates `a,b` and any real couplings `c,d`, a true period-two orbit
on the predator-free axis exists iff `a>3`; on the prey-free axis it exists iff `b>3`.
Two-step periodicity is accompanied by failure of one-step fixedness, excluding the
coincident roots at the threshold.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, equation (1); the axial
period-two criterion is derived here by factoring the second logistic iterate. -/
theorem axial_twoCycle_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c d : ℝ) :
    let F := step a b c d
    ((∃ x : ℝ, F (F (x, 0)) = (x, 0) ∧ F (x, 0) ≠ (x, 0)) ↔ 3 < a) ∧
    ((∃ y : ℝ, F (F (0, y)) = (0, y) ∧ F (0, y) ≠ (0, y)) ↔ 3 < b) := by
  constructor
  · simpa [step, Prod.mk.injEq] using logistic_twoCycle_iff ha
  · simpa [step, Prod.mk.injEq] using logistic_twoCycle_iff hb

/-- Fix real `b,c,d` with `b ≠ 0,3`. In a neighborhood of the prey-free transverse flip
threshold `(a,x,y)=((bc-b-c)/b,0,(b-1)/b)`, every two-step periodic state whose prey
coordinates at both steps are nonnegative is already fixed. The statement does not exclude
orbits on the full real plane that leave the nonnegative quadrant.

Sources: Al-Kaff et al., doi:10.1038/s41598-024-62439-8, equation (1) and Theorem 10;
the nonnegative-state obstruction is derived here. -/
theorem preyFree_no_nonnegative_twoCycle {b : ℝ} (hb : b ≠ 0) (hb₃ : b ≠ 3) (c d : ℝ) :
    ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 ((b * c - b - c) / b, 0, (b - 1) / b),
      let F := step w.1 b c d
      0 ≤ w.2.1 → 0 ≤ (F w.2).1 → F (F w.2) = w.2 → F w.2 = w.2 := by
  let z : ℝ × ℝ × ℝ := ((b * c - b - c) / b, 0, (b - 1) / b)
  let g := fun w : ℝ × ℝ × ℝ => w.1 * (1 - w.2.1) - c * w.2.2
  let Q := fun t : ℝ => b ^ 2 * t ^ 2 - b * (b + 1) * t + b + 1
  have hg : g z = -1 := by dsimp [g, z]; field_simp; ring
  have hQ : Q z.2.2 = 3 - b := by dsimp [Q, z]; field_simp; ring
  have hneg : ∀ᶠ w in 𝓝 z, g w < 0 := by
    apply ContinuousAt.eventually_lt (g := fun _ => (0 : ℝ)) (by dsimp [g]; fun_prop)
      continuousAt_const
    rw [hg]
    norm_num
  have hpos : ∀ᶠ w : ℝ × ℝ × ℝ in 𝓝 z, 0 < |Q w.2.2| := by
    apply ContinuousAt.eventually_lt (f := fun _ => (0 : ℝ)) continuousAt_const
      (by dsimp [Q]; fun_prop)
    rw [hQ]
    exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hb₃))
  filter_upwards [hneg, hpos] with w hw hq
  rcases w with ⟨a, x, y⟩
  dsimp only
  intro hx hnext hper
  have hx0 : x = 0 := by
    rcases eq_or_lt_of_le hx with h | h
    · exact h.symm
    · have ht := mul_neg_of_pos_of_neg h hw
      change x * (a * (1 - x) - c * y) < 0 at ht
      change 0 ≤ a * x * (1 - x) - c * x * y at hnext
      linarith only [ht, hnext]
  subst x
  have h : b * (b * y * (1 - y)) * (1 - b * y * (1 - y)) = y := by
    simpa [step] using congrArg Prod.snd hper
  have hz := logistic_second_sub b y
  dsimp only at hz
  rw [h, sub_self] at hz
  have hh := sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right (abs_pos.mp hq))
  simpa [step] using hh

end CoupledLogisticPredatorPrey
