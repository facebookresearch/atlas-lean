/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.QuadraticDelay
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Algebra.QuadraticPositiveRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The characteristic equation of the delayed harvested predator–prey model

The quadratic remainder of the vector field identifies the instantaneous and delayed
linear terms. Their characteristic determinant is the scalar quasipolynomial. At a positive
harvested equilibrium the two strict zero-delay inequalities force two distinct frequencies.
The crossing statements concern individual spectral branches, not necessarily a change of
stability of the whole equilibrium at each crossing.
-/

@[expose] public section

open Complex Filter
open scoped Topology Matrix

namespace DelayedHarvestedPredatorPrey

/-- With current populations `x,y` and delayed prey `s`, the vector field is
`(r x - a x s - b x y - h, c x y - d y - k)`. The identity is defined for real inputs;
positive parameters and populations give the biological model.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.1, equation (1). -/
noncomputable def field (r a b c d h k x y s : ℝ) : ℝ × ℝ :=
  (r * x - a * x * s - b * x * y - h, c * x * y - d * y - k)

/-- At any constant state `(x,y,x)`, the increment for current perturbations `(u,v)` and
lagged perturbation `w` equals the two linear terms plus the exact quadratic remainder
`(-a u w - b u v, c u v)`. This identity holds for arbitrary real parameters and states.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equations (5)–(8); remainder derived here. -/
theorem field_increment (r a b c d h k x y u v w : ℝ) :
    field r a b c d h k (x + u) (y + v) (x + w) - field r a b c d h k x y x =
      ((r - a * x - b * y) * u - b * x * v - a * x * w,
        c * y * u + (c * x - d) * v) + (-a * u * w - b * u * v, c * u * v) := by
  apply Prod.ext <;> dsimp [field] <;> ring

/-- At a real constant state `(x,y)`, put `p = r - a x - b y`, `s = c x - d`.
The characteristic coefficients `(a₁,a₂,a₃,a₄)` are `(-p-s, p s + b c x y, a x, -a x s)`.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equation (10). -/
noncomputable def coefficients (r a b c d x y : ℝ) : QuadraticDelay :=
  ⟨-(r - a * x - b * y) - (c * x - d), (r - a * x - b * y) * (c * x - d) + b * c * x * y,
    a * x, -(a * x) * (c * x - d)⟩

/-- For real parameters, constant state, real delay `τ` and complex spectral parameter `z`,
the determinant of `zI - A - exp(-zτ) B`, written entrywise from the two linear terms,
is `z² + a₁z + a₂ + (a₃z + a₄) exp(-zτ)` with the harvested-model coefficients.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equations (7)–(10). -/
theorem characteristic_det (r a b c d x y τ : ℝ) (z : ℂ) :
    Matrix.det !![z - ↑(r - a * x - b * y) + ↑(a * x) * exp (-(z * τ)), ↑(b * x);
      -↑(c * y), z - ↑(c * x - d)] = (coefficients r a b c d x y).characteristic τ z := by
  rw [Matrix.det_fin_two_of]
  unfold QuadraticDelay.characteristic coefficients
  push_cast
  ring

/-- At zero delay all characteristic roots have negative real part exactly when
`a₁ + a₃ > 0` and `a₂ + a₄ > 0`, for the coefficients of any real constant state.
This is a spectral criterion, not a converse to nonlinear linearized stability.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equations (11)–(12). -/
theorem zeroDelay_stability_iff (r a b c d x y : ℝ) :
    let q := coefficients r a b c d x y
    (∀ z : ℂ, q.characteristic 0 z = 0 → z.re < 0) ↔ 0 < q.a + q.c ∧ 0 < q.b + q.d := by
  intro q
  have h (z : ℂ) : q.characteristic 0 z = z ^ 2 + ↑(q.a + q.c) * z + ↑(q.b + q.d) := by
    simp [QuadraticDelay.characteristic]; ring
  simpa [h, Polynomial.IsHurwitz] using Polynomial.isHurwitz_monicQuadratic_iff
    (q.a + q.c) (q.b + q.d)

/-- For any real delay, zero cannot be a characteristic root when `a₂ + a₄ > 0`.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, argument following (12). -/
theorem zero_not_root (r a b c d x y τ : ℝ) :
    let q := coefficients r a b c d x y
    0 < q.b + q.d → q.characteristic τ 0 ≠ 0 := by
  intro q h
  simpa [QuadraticDelay.characteristic, ← Complex.ofReal_add] using h.ne'

private theorem delayed_ne (q : QuadraticDelay) {ω : ℝ} (hc : 0 < q.c) (hω : 0 < ω) :
    (q.c : ℂ) * (ω * I) + q.d ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [mul_im, mul_re] at hi
  exact (mul_pos hc hω).ne' (by simpa using hi)

/-- For a positive equilibrium `(x,y)` with positive harvests `h,k`, assume the two strict
zero-delay inequalities. Writing `α = a₁² - 2a₂ - a₃²`, `β = a₂² - a₄²`, and
`u± = (-α ± √(α² - 4β))/2`, one has `0 < u₋ < u₊`. At every `ω > 0` and `τ ≥ 0`, the pair
`±iω` is characteristic exactly when `ω²` is one of these values and
`τ = (phase(ω) + 2πn)/ω` for a natural `n`. Other parameters may be arbitrary reals.

Sources: J. A. Collera, arXiv:2009.12666v2, §§2.1–2.3, (2), (12)–(21), Lemma 1.
That the model hypotheses force the two-frequency case is derived here. -/
theorem criticalDelays (r a b c d h k x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hh : 0 < h)
    (hk : 0 < k) (heq : field r a b c d h k x y x = 0) :
    let q := coefficients r a b c d x y
    let α := q.a ^ 2 - 2 * q.b - q.c ^ 2
    let β := q.b ^ 2 - q.d ^ 2
    let u₋ := (-α - √(α ^ 2 - 4 * β)) / 2
    let u₊ := (-α + √(α ^ 2 - 4 * β)) / 2
    0 < q.a + q.c → 0 < q.b + q.d →
      0 < u₋ ∧ u₋ < u₊ ∧ ∀ ω > 0, ∀ τ ≥ 0,
        (q.characteristic τ (ω * I) = 0 ∧ q.characteristic τ (-(ω * I)) = 0) ↔
        (ω ^ 2 = u₋ ∨ ω ^ 2 = u₊) ∧ ∃ n : ℕ, τ = (q.phase ω + n * (2 * Real.pi)) / ω := by
  intro q α β u₋ u₊ hac hbd
  have hx' : x * (r - a * x - b * y) = h := by
    have h₁ := congrArg Prod.fst heq
    dsimp [field] at h₁; linear_combination h₁
  have hy' : y * (c * x - d) = k := by
    have h₂ := congrArg Prod.snd heq
    dsimp [field] at h₂; linear_combination h₂
  have hp := pos_of_mul_pos_right (hx' ▸ hh : 0 < x * (r - a * x - b * y)) hx.le
  have hs := pos_of_mul_pos_right (hy' ▸ hk : 0 < y * (c * x - d)) hy.le
  have hA : q.a < 0 := by dsimp [q, coefficients]; linarith
  have hC : 0 < q.c := by linarith
  have hD : q.d < 0 := by
    change -(a * x) * (c * x - d) < 0
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hC) hs
  have hB : 0 < q.b := by linarith
  have hβ : 0 < β := by dsimp [β]; nlinarith [mul_pos hbd (show 0 < q.b - q.d by linarith)]
  have hgap : q.a ^ 2 < q.c ^ 2 := by nlinarith [mul_pos hac (show 0 < q.c - q.a by linarith)]
  have hval : q.b ^ 2 + α * q.b + β < 0 := by
    dsimp [α, β]; nlinarith [mul_pos hB (sub_pos.mpr hgap), sq_nonneg q.d]
  have hα : α < 0 := by by_contra! h; nlinarith [mul_nonneg h hB.le, sq_nonneg q.b]
  have hΔ : 0 < α ^ 2 - 4 * β := by nlinarith [sq_nonneg (2 * q.b + α)]
  have hroot := Real.setOf_pos_quadratic_eq_zero_eq_pair (a := 1) zero_lt_one hα hβ
    (by simpa [discrim] using hΔ)
  have hset : {u : ℝ | 0 < u ∧ q.frequencyPoly u = 0} = {u₋, u₊} := by
    simpa [QuadraticDelay.frequencyPoly, discrim, u₋, u₊, α, β] using hroot
  have hl : u₋ ∈ {u : ℝ | 0 < u ∧ q.frequencyPoly u = 0} := by rw [hset]; simp
  refine ⟨hl.1, by dsimp [u₋, u₊]; linarith [Real.sqrt_pos.mpr hΔ], ?_⟩
  intro ω hω τ hτ
  have hmem := Set.ext_iff.mp hset (ω ^ 2)
  simp only [Set.mem_setOf_eq, sq_pos_of_pos hω, true_and, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hmem
  have hstar := q.characteristic_conj τ (ω * I)
  simp [Complex.star_def] at hstar
  have hpair : (q.characteristic τ (ω * I) = 0 ∧ q.characteristic τ (-(ω * I)) = 0) ↔
      q.characteristic τ (ω * I) = 0 := by
    refine ⟨And.left, fun H => ⟨H, ?_⟩⟩
    simpa [H] using hstar
  rw [hpair, q.imaginaryRoot_iff hω hτ (delayed_ne q hC hω), hmem]

/-- At a critical delay `τ` for a positive frequency `ω`, let `u` be another root of the
frequency polynomial. If `a x > 0` and `u ≠ ω²`, a local root branch through `iω` has real
velocity `v` with `v (ω² - u) > 0`. Thus the larger frequency crosses right and the smaller
crosses left. This compares roots at a single crossing, not the total number of unstable roots.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.4. -/
theorem crossingDirection (r a b c d x y : ℝ) {ω τ u : ℝ} (hax : 0 < a * x) (hω : 0 < ω)
    (hτ : 0 ≤ τ) (hne : ω ^ 2 ≠ u) :
    let q := coefficients r a b c d x y
    q.characteristic τ (ω * I) = 0 → q.frequencyPoly u = 0 →
      ∃ (g : ℝ → ℂ) (v : ℝ), g τ = ω * I ∧ (∀ᶠ t in 𝓝 τ, q.characteristic t (g t) = 0) ∧
        DifferentiableAt ℝ g τ ∧ HasDerivAt (fun t => (g t).re) v τ ∧ 0 < v * (ω ^ 2 - u) := by
  intro q hr hu
  have hQ := delayed_ne q hax hω
  have hf := ((q.imaginaryRoot_iff hω hτ hQ).mp hr).1
  have hfac : (ω ^ 2 - u) * (ω ^ 2 + u + (q.a ^ 2 - 2 * q.b - q.c ^ 2)) = 0 := by
    unfold QuadraticDelay.frequencyPoly at hu hf
    linear_combination hf - hu
  have hsum := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hder : 2 * ω ^ 2 + (q.a ^ 2 - 2 * q.b - q.c ^ 2) = ω ^ 2 - u := by linarith
  simpa only [hder] using q.exists_crossingBranch hω hr hQ (hder ▸ sub_ne_zero.mpr hne)

end DelayedHarvestedPredatorPrey
