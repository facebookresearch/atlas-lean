/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import MathlibExt.Probability.Martingale.BurkholderBellman

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderZigzag

open Set
open MathlibExt.Probability.Martingale.BurkholderBellman
open MathlibExt.Analysis.BeurlingAhlfors (pstar)

/-!
# The zigzag property of Burkholder's function

We prove `BurkholderZigzag p` for every `p > 1`: along every line of slope `e` with `|e| ≤ 1`,
Burkholder's function `u_p(x, y) = α_p (|y| - β_p |x|)(|x| + |y|)^{p-1}` lies below its tangent
line with slope `burkholderD p x y e`.

## Method

* On the closed quadrant `a, b ≥ 0`, write `G(a, b) = α (b - β a)(a + b)^{p-1}` (so that
  `u_p x y = G |x| |y|`) with partial derivatives `Ga`, `Gb`. Along a segment of slope at most one
  in absolute value, `τ ↦ G` has second derivative
  `α (p-1) w^{p-3} (d+k) (2 (k - β d) w + (p-2)(b - β a)(d+k)) ≤ 0`; the bracket is linear in
  the point `(a, b)` and both of its coefficients are nonpositive because `β ≥ p - 1` and
  `(p - 1) β ≥ 1`. Integrating twice (`quadG_tangent`) gives the tangent inequality on the
  quadrant.
* `Ga ≤ 0` on the quadrant and `Gb (a, 0) ≤ 0`, so the kinks of `u_p` at the axes are concave,
  and `burkholderD` (which uses `Real.sign 0 = 0`) is a valid supergradient there.
* Along the line `τ ↦ (x + τ, y + e τ)` the property `SegOK s t` (tangent inequality from `s`
  forward to `t` together with monotonicity of the slope) holds on every piece not crossing an
  axis, and is transitive; splitting at the (at most two) axis crossings gives it on `[0, h]`.
  The case `h < 0` follows from the symmetry `u_p (-x) (-y) = u_p x y`.

Source: D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
transforms*, Ann. Probab. 12 (1984), 647–702.
-/

variable {p : ℝ}

/-! ## Constants -/

theorem sub_one_le_burkholderβ (p : ℝ) : p - 1 ≤ burkholderβ p := by
  have := le_max_left p (p / (p - 1))
  unfold burkholderβ pstar
  linarith

theorem one_le_mul_burkholderβ (hp : 1 < p) : 1 ≤ (p - 1) * burkholderβ p := by
  have h1 : (0 : ℝ) < p - 1 := by linarith
  have h2 := le_max_right p (p / (p - 1))
  have h3 : (p - 1) * (p / (p - 1) - 1) = 1 := by field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 1) h1.le
  unfold burkholderβ pstar
  linarith

/-! ## Burkholder's function on the quadrant -/

/-- Burkholder's function on the closed quadrant: `u_p x y = quadG p |x| |y|`. -/
noncomputable def quadG (p a b : ℝ) : ℝ :=
  burkholderα p * (b - burkholderβ p * a) * (a + b) ^ (p - 1)

/-- The partial derivative of `quadG` in `a` (taken to be `0` at the origin). -/
noncomputable def quadGa (p a b : ℝ) : ℝ :=
  burkholderα p * (a + b) ^ (p - 1) *
    ((-(p * burkholderβ p) * a + (p - 1 - burkholderβ p) * b) / (a + b))

/-- The partial derivative of `quadG` in `b` (taken to be `0` at the origin). -/
noncomputable def quadGb (p a b : ℝ) : ℝ :=
  burkholderα p * (a + b) ^ (p - 1) *
    (((1 - (p - 1) * burkholderβ p) * a + p * b) / (a + b))

theorem burkholderU_eq_quadG (x y : ℝ) : burkholderU p x y = quadG p |x| |y| := rfl

theorem burkholderD_eq (x y e : ℝ) :
    burkholderD p x y e =
      Real.sign x * quadGa p |x| |y| + e * (Real.sign y * quadGb p |x| |y|) := by
  unfold burkholderD quadGa quadGb
  ring

/-- `u_p` is nonincreasing in `|x|`: `∂ₐG ≤ 0` on the quadrant. -/
theorem quadGa_nonpos (hp : 1 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    quadGa p a b ≤ 0 := by
  have hβ := one_le_burkholderβ hp
  have hβ' := sub_one_le_burkholderβ p
  unfold quadGa
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (burkholderα_nonneg hp) (Real.rpow_nonneg (by linarith) _)) ?_
  refine div_nonpos_iff.mpr (Or.inr ⟨?_, by linarith⟩)
  have : 0 ≤ p * burkholderβ p := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg this ha, mul_nonneg (by linarith : 0 ≤ burkholderβ p - (p - 1)) hb]

/-- The kink of `u_p` across the `x`-axis is concave: `∂_b G (a, 0) ≤ 0`. -/
theorem quadGb_zero_nonpos (hp : 1 < p) {a : ℝ} (ha : 0 ≤ a) : quadGb p a 0 ≤ 0 := by
  have h := one_le_mul_burkholderβ hp
  unfold quadGb
  refine mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (burkholderα_nonneg hp) (Real.rpow_nonneg (by linarith) _)) ?_
  refine div_nonpos_iff.mpr (Or.inr ⟨?_, by linarith⟩)
  nlinarith [mul_nonneg (by linarith : 0 ≤ (p - 1) * burkholderβ p - 1) ha]

/-- The sign of the second derivative of `quadG` along a direction `(d, k)` with `|k| ≤ |d|`,
at a point `(A, B)` of the quadrant. -/
theorem quad_second_nonpos (hp : 1 < p) {A B d k : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hk : |k| ≤ |d|) :
    (d + k) * (2 * (k - burkholderβ p * d) * (A + B) +
      (p - 1 - 1) * (B - burkholderβ p * A) * (d + k)) ≤ 0 := by
  have hβ := one_le_burkholderβ hp
  have hβ' := sub_one_le_burkholderβ p
  have hqβ := one_le_mul_burkholderβ hp
  set β := burkholderβ p
  have hkd : k ^ 2 ≤ d ^ 2 := sq_le_sq.mpr hk
  have hT : 0 ≤ d ^ 2 + d * k := by
    have h1 : |d * k| ≤ d ^ 2 := by
      rw [abs_mul, sq, ← abs_mul_abs_self d]
      exact mul_le_mul_of_nonneg_left hk (abs_nonneg d)
    linarith [neg_abs_le (d * k)]
  have hcB : (d + k) * (p * k + (p - 2 - 2 * β) * d) ≤ 0 := by
    have e : (d + k) * (p * k + (p - 2 - 2 * β) * d) =
        p * (k ^ 2 - d ^ 2) + 2 * (p - 1 - β) * (d ^ 2 + d * k) := by ring
    rw [e]
    have h1 : p * (k ^ 2 - d ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 : 2 * (p - 1 - β) * (d ^ 2 + d * k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hT
    linarith
  have hcA : (d + k) * ((2 - (p - 2) * β) * k - p * β * d) ≤ 0 := by
    rcases le_total 0 (2 - (p - 2) * β) with hm | hm
    · have e : (d + k) * ((2 - (p - 2) * β) * k - p * β * d) =
          (2 - (p - 2) * β) * (k ^ 2 - d ^ 2) + (2 - 2 * ((p - 1) * β)) * (d ^ 2 + d * k) := by
        ring
      rw [e]
      have h1 : (2 - (p - 2) * β) * (k ^ 2 - d ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hm (by linarith)
      have h2 : (2 - 2 * ((p - 1) * β)) * (d ^ 2 + d * k) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hT
      linarith
    · have e : (d + k) * ((2 - (p - 2) * β) * k - p * β * d) =
          (2 - (p - 2) * β) * (d + k) ^ 2 - (2 + 2 * β) * (d ^ 2 + d * k) := by ring
      rw [e]
      have h1 : (2 - (p - 2) * β) * (d + k) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg _)
      have h2 : 0 ≤ (2 + 2 * β) * (d ^ 2 + d * k) := mul_nonneg (by linarith) hT
      linarith
  have e : (d + k) * (2 * (k - β * d) * (A + B) + (p - 1 - 1) * (B - β * A) * (d + k)) =
      B * ((d + k) * (p * k + (p - 2 - 2 * β) * d)) +
        A * ((d + k) * ((2 - (p - 2) * β) * k - p * β * d)) := by ring
  rw [e]
  have h1 := mul_nonpos_of_nonneg_of_nonpos hB hcB
  have h2 := mul_nonpos_of_nonneg_of_nonpos hA hcA
  linarith

/-- **Tangent inequality on the quadrant.** For points `(a, b)`, `(a', b')` of the closed
quadrant with `|b' - b| ≤ |a' - a|`, `G` lies below its tangent plane at `(a, b)`. -/
theorem quadG_tangent (hp : 1 < p) {a b a' b' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (hk : |b' - b| ≤ |a' - a|) :
    quadG p a' b' ≤ quadG p a b + quadGa p a b * (a' - a) + quadGb p a b * (b' - b) := by
  have hβ := one_le_burkholderβ hp
  have hα := burkholderα_nonneg hp
  rcases (add_nonneg ha hb).lt_or_eq with hw | hw
  swap
  · -- the origin
    have h0a : a = 0 := by linarith
    have h0b : b = 0 := by linarith
    subst h0a h0b
    have hba : b' ≤ a' := by
      simpa [abs_of_nonneg ha', abs_of_nonneg hb'] using hk
    have hG0 : quadG p 0 0 = 0 := by simp [quadG]
    have hGa0 : quadGa p 0 0 = 0 := by simp [quadGa]
    have hGb0 : quadGb p 0 0 = 0 := by simp [quadGb]
    rw [hG0, hGa0, hGb0]
    simp only [zero_mul, add_zero]
    unfold quadG
    refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα ?_)
      (Real.rpow_nonneg (by linarith) _)
    nlinarith
  -- the segment `τ ↦ (a + τ d, b + τ k)`
  set d := a' - a with hd
  set k := b' - b with hkdef
  set W : ℝ → ℝ := fun τ => (a + b) + τ * (d + k) with hW
  set Z : ℝ → ℝ := fun τ => (b - burkholderβ p * a) + τ * (k - burkholderβ p * d) with hZ
  set ψ : ℝ → ℝ := fun τ => burkholderα p * Z τ * W τ ^ (p - 1) with hψ
  set ψ1 : ℝ → ℝ := fun τ =>
    burkholderα p * ((k - burkholderβ p * d) * W τ ^ (p - 1) +
      (p - 1) * Z τ * W τ ^ (p - 1 - 1) * (d + k)) with hψ1
  set ψ2 : ℝ → ℝ := fun τ =>
    burkholderα p * (p - 1) * W τ ^ (p - 1 - 1 - 1) *
      ((d + k) * (2 * (k - burkholderβ p * d) * W τ + (p - 1 - 1) * Z τ * (d + k))) with hψ2
  have hWeq : ∀ τ, W τ = (1 - τ) * (a + b) + τ * (a' + b') := by
    intro τ; simp only [hW, hd, hkdef]; ring
  have hWpos : ∀ τ ∈ Ico (0 : ℝ) 1, 0 < W τ := by
    intro τ hτ
    rw [hWeq]
    have : 0 < (1 - τ) * (a + b) := mul_pos (by linarith [hτ.2]) hw
    nlinarith [hτ.1, add_nonneg ha' hb']
  have hAB : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ a + τ * d ∧ 0 ≤ b + τ * k := by
    intro τ hτ
    constructor
    · have : a + τ * d = (1 - τ) * a + τ * a' := by simp only [hd]; ring
      rw [this]; nlinarith [hτ.1, hτ.2]
    · have : b + τ * k = (1 - τ) * b + τ * b' := by simp only [hkdef]; ring
      rw [this]; nlinarith [hτ.1, hτ.2]
  have hWZ : ∀ τ, W τ = (a + τ * d) + (b + τ * k) ∧
      Z τ = (b + τ * k) - burkholderβ p * (a + τ * d) := by
    intro τ; constructor <;> simp only [hW, hZ] <;> ring
  -- derivatives
  have dW : ∀ τ, HasDerivAt W (d + k) τ := by
    intro τ
    rw [hW]
    simpa using ((hasDerivAt_id τ).mul_const (d + k)).const_add (a + b)
  have dZ : ∀ τ, HasDerivAt Z (k - burkholderβ p * d) τ := by
    intro τ
    rw [hZ]
    simpa using
      ((hasDerivAt_id τ).mul_const (k - burkholderβ p * d)).const_add (b - burkholderβ p * a)
  have dψ : ∀ τ, 0 < W τ → HasDerivAt ψ (ψ1 τ) τ := by
    intro τ hτ
    have h1 := (dW τ).rpow_const (p := p - 1) (Or.inl hτ.ne')
    have h2 := ((dZ τ).const_mul (burkholderα p)).mul h1
    convert h2 using 1
    simp only [hψ1]; ring
  have dψ1 : ∀ τ, 0 < W τ → HasDerivAt ψ1 (ψ2 τ) τ := by
    intro τ hτ
    have h1 := (dW τ).rpow_const (p := p - 1) (Or.inl hτ.ne')
    have h2 := (dW τ).rpow_const (p := p - 1 - 1) (Or.inl hτ.ne')
    have h3 := ((h1.const_mul (k - burkholderβ p * d)).add
      ((((dZ τ).const_mul (p - 1)).mul h2).mul_const (d + k))).const_mul (burkholderα p)
    convert h3 using 1
    have e : W τ ^ (p - 1 - 1) = W τ ^ (p - 1 - 1 - 1) * W τ := by
      rw [← Real.rpow_add_one hτ.ne']; ring_nf
    simp only [hψ2]
    rw [e]
    ring
  -- `ψ'' ≤ 0` on the open segment
  have hψ2_nonpos : ∀ τ ∈ Ioo (0 : ℝ) 1, ψ2 τ ≤ 0 := by
    intro τ hτ
    obtain ⟨hA, hB⟩ := hAB τ ⟨hτ.1.le, hτ.2.le⟩
    have hk' : |k| ≤ |d| := hk
    have hs := quad_second_nonpos hp hA hB hk'
    obtain ⟨eW, eZ⟩ := hWZ τ
    simp only [hψ2]
    rw [eW, eZ]
    refine mul_nonpos_of_nonneg_of_nonpos ?_ hs
    exact mul_nonneg (mul_nonneg hα (by linarith))
      (Real.rpow_nonneg (by rw [← eW]; exact (hWpos τ ⟨hτ.1.le, hτ.2⟩).le) _)
  -- `ψ'` is antitone on `[0, 1)`
  have hanti : AntitoneOn ψ1 (Ico 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := ψ2) (convex_Ico 0 1) ?_ ?_ ?_
    · intro τ hτ
      exact (dψ1 τ (hWpos τ hτ)).continuousAt.continuousWithinAt
    · intro τ hτ
      rw [interior_Ico] at hτ
      exact (dψ1 τ (hWpos τ ⟨hτ.1.le, hτ.2⟩)).hasDerivWithinAt
    · intro τ hτ
      rw [interior_Ico] at hτ
      exact hψ2_nonpos τ hτ
  -- `ψ τ - τ ψ'(0)` is antitone on `[0, 1]`
  have hcont : Continuous ψ := by
    have hp1 : 0 ≤ p - 1 := by linarith
    have hWc : Continuous W := by simp only [hW]; fun_prop
    have hZc : Continuous Z := by simp only [hZ]; fun_prop
    exact (continuous_const.mul hZc).mul ((Real.continuous_rpow_const hp1).comp hWc)
  have hg : AntitoneOn (fun τ => ψ τ - τ * ψ1 0) (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun τ => ψ1 τ - ψ1 0)
      (convex_Icc 0 1) (by fun_prop) ?_ ?_
    · intro τ hτ
      rw [interior_Icc] at hτ
      exact ((dψ τ (hWpos τ ⟨hτ.1.le, hτ.2⟩)).sub
        (hasDerivAt_mul_const (ψ1 0))).hasDerivWithinAt
    · intro τ hτ
      rw [interior_Icc] at hτ
      have := hanti (left_mem_Ico.mpr one_pos) ⟨hτ.1.le, hτ.2⟩ hτ.1.le
      linarith
  have h01 := hg (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [one_mul, zero_mul, sub_zero] at h01
  -- identify the endpoints and the initial slope
  have e1 : ψ 1 = quadG p a' b' := by
    simp only [hψ, hW, hZ, hd, hkdef, quadG, one_mul]
    rw [show a + b + (a' - a + (b' - b)) = a' + b' by ring]
    ring
  have e0 : ψ 0 = quadG p a b := by
    simp only [hψ, hW, hZ, quadG, zero_mul, add_zero]
  have eD : ψ1 0 = quadGa p a b * d + quadGb p a b * k := by
    simp only [hψ1, hW, hZ, zero_mul, add_zero, quadGa, quadGb]
    rw [Real.rpow_sub_one hw.ne' (p - 1)]
    generalize (a + b) ^ (p - 1) = P
    field_simp
    ring
  rw [← e1, ← e0]
  linarith

/-! ## Along a line of slope `e` -/

/-- The segment property along the line `τ ↦ (x + τ, y + e τ)` from `s` to `t`: the tangent
inequality at `s` holds at `t`, and the slope does not increase from `s` to `t`. -/
def SegOK (p x y e s t : ℝ) : Prop :=
  burkholderU p (x + t) (y + e * t) ≤
      burkholderU p (x + s) (y + e * s) + burkholderD p (x + s) (y + e * s) e * (t - s) ∧
    burkholderD p (x + t) (y + e * t) e ≤ burkholderD p (x + s) (y + e * s) e

theorem SegOK.refl (x y e s : ℝ) : SegOK p x y e s s := by
  simp [SegOK]

theorem SegOK.trans {x y e r s t : ℝ} (hst : s ≤ t) (h1 : SegOK p x y e r s)
    (h2 : SegOK p x y e s t) : SegOK p x y e r t := by
  refine ⟨?_, h2.2.trans h1.2⟩
  have := mul_le_mul_of_nonneg_right h1.2 (sub_nonneg.mpr hst)
  nlinarith [h1.1, h2.1]

/-- One coordinate of the tangent step: `|X + δ| - |X|` against the slope `sign X * δ`, for a
coefficient `G` that is nonpositive when `X = 0`. -/
theorem coord_fwd {G X δ : ℝ} (hprod : 0 ≤ X * (X + δ)) (hG : X = 0 → G * |δ| ≤ 0) :
    G * (|X + δ| - |X|) ≤ Real.sign X * δ * G := by
  rcases lt_trichotomy X 0 with hX | hX | hX
  · have : X + δ ≤ 0 := by nlinarith
    rw [abs_of_nonpos this, abs_of_neg hX, Real.sign_of_neg hX]
    linarith
  · subst hX
    simpa using hG rfl
  · have : 0 ≤ X + δ := by nlinarith
    rw [abs_of_nonneg this, abs_of_pos hX, Real.sign_of_pos hX]
    linarith

theorem coord_bwd {G X δ : ℝ} (hprod : 0 ≤ X * (X - δ)) (hG : X = 0 → G * |δ| ≤ 0) :
    Real.sign X * δ * G ≤ G * (|X| - |X - δ|) := by
  have h := coord_fwd (G := G) (X := X) (δ := -δ) (by simpa [sub_eq_add_neg] using hprod)
    (by simpa using hG)
  rw [← sub_eq_add_neg] at h
  linarith

/-- **No axis crossing.** If neither coordinate changes sign strictly inside `[s, t]`, the
segment property holds. -/
theorem segOK_of_noCross (hp : 1 < p) {x y e s t : ℝ} (he : |e| ≤ 1) (hst : s ≤ t)
    (hx : 0 ≤ (x + s) * (x + t)) (hy : 0 ≤ (y + e * s) * (y + e * t)) : SegOK p x y e s t := by
  rcases hst.eq_or_lt with heq | hlt
  · subst heq; exact SegOK.refl x y e s
  simp only [SegOK]
  set Δ := t - s with hΔ
  have hΔpos : 0 < Δ := sub_pos.mpr hlt
  set X := x + s
  set Y := y + e * s
  have hX' : x + t = X + Δ := by simp only [X, hΔ]; ring
  have hY' : y + e * t = Y + e * Δ := by simp only [Y, hΔ]; ring
  rw [hX'] at hx ⊢
  rw [hY'] at hy ⊢
  simp only [burkholderU_eq_quadG, burkholderD_eq]
  -- the quadrant points
  set a := |X|
  set b := |Y|
  set a' := |X + Δ|
  set b' := |Y + e * Δ|
  have hda : |a' - a| = Δ := by
    rcases le_or_gt 0 X with h0 | h0
    · simp only [a, a', abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ X + Δ)]
      rw [show X + Δ - X = Δ by ring, abs_of_pos hΔpos]
    · have : X + Δ ≤ 0 := by nlinarith
      simp only [a, a', abs_of_neg h0, abs_of_nonpos this]
      rw [show -(X + Δ) - -X = -Δ by ring, abs_neg, abs_of_pos hΔpos]
  have hdb : |b' - b| ≤ Δ := by
    calc |b' - b| ≤ |(Y + e * Δ) - Y| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |e| * Δ := by rw [add_sub_cancel_left, abs_mul, abs_of_pos hΔpos]
      _ ≤ 1 * Δ := mul_le_mul_of_nonneg_right he hΔpos.le
      _ = Δ := one_mul Δ
  have hk : |b' - b| ≤ |a' - a| := hda ▸ hdb
  have hk' : |b - b'| ≤ |a - a'| := by rwa [abs_sub_comm b, abs_sub_comm a]
  have ha := abs_nonneg X
  have hb := abs_nonneg Y
  have ha' := abs_nonneg (X + Δ)
  have hb' := abs_nonneg (Y + e * Δ)
  have T1 := quadG_tangent hp ha hb ha' hb' hk
  have T2 := quadG_tangent hp ha' hb' ha hb hk'
  -- the slope at `s` dominates the quadrant slope
  have F1 : quadGa p a b * (a' - a) ≤ Real.sign X * Δ * quadGa p a b :=
    coord_fwd hx fun _ =>
      mul_nonpos_of_nonpos_of_nonneg (quadGa_nonpos hp ha hb) (abs_nonneg _)
  have F2 : quadGb p a b * (b' - b) ≤ Real.sign Y * (e * Δ) * quadGb p a b := by
    refine coord_fwd hy fun hY0 => ?_
    have : b = 0 := by simp only [b, hY0, abs_zero]
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg (quadGb_zero_nonpos hp ha) (abs_nonneg _)
  -- the slope at `t` is dominated by the quadrant slope
  have B1 : Real.sign (X + Δ) * Δ * quadGa p a' b' ≤ quadGa p a' b' * (a' - a) := by
    have h := coord_bwd (G := quadGa p a' b') (X := X + Δ) (δ := Δ)
      (by rw [add_sub_cancel_right]; linarith [hx, mul_comm X (X + Δ)])
      fun _ => mul_nonpos_of_nonpos_of_nonneg (quadGa_nonpos hp ha' hb') (abs_nonneg _)
    rwa [add_sub_cancel_right] at h
  have B2 : Real.sign (Y + e * Δ) * (e * Δ) * quadGb p a' b' ≤ quadGb p a' b' * (b' - b) := by
    have h := coord_bwd (G := quadGb p a' b') (X := Y + e * Δ) (δ := e * Δ)
      (by rw [add_sub_cancel_right]; linarith [hy, mul_comm Y (Y + e * Δ)])
      fun hY0 => by
        have : b' = 0 := by simp only [b', hY0, abs_zero]
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg (quadGb_zero_nonpos hp ha') (abs_nonneg _)
    rwa [add_sub_cancel_right] at h
  constructor
  · nlinarith [T1, F1, F2]
  · have key : (Real.sign (X + Δ) * quadGa p a' b' +
        e * (Real.sign (Y + e * Δ) * quadGb p a' b')) * Δ ≤
        (Real.sign X * quadGa p a b + e * (Real.sign Y * quadGb p a b)) * Δ := by
      nlinarith [T1, T2, F1, F2, B1, B2]
    exact le_of_mul_le_mul_right key hΔpos

theorem prod_mid_left {X s c t : ℝ} (hsc : s ≤ c) (hct : c ≤ t)
    (h : 0 ≤ (X + s) * (X + t)) :
    0 ≤ (X + s) * (X + c) := by
  rcases le_total 0 (X + s) with h1 | h1
  · exact mul_nonneg h1 (by linarith)
  · rcases le_total (X + t) 0 with h2 | h2
    · exact mul_nonneg_of_nonpos_of_nonpos h1 (by linarith)
    · have : (X + s) * (X + t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2
      have h0 : (X + s) * (X + t) = 0 := le_antisymm this h
      rcases mul_eq_zero.mp h0 with h3 | h3
      · rw [h3, zero_mul]
      · nlinarith

theorem prod_mid_right {X s c t : ℝ} (hsc : s ≤ c) (hct : c ≤ t)
    (h : 0 ≤ (X + s) * (X + t)) :
    0 ≤ (X + c) * (X + t) := by
  have := prod_mid_left (X := -X) (s := -t) (c := -c) (t := -s) (by linarith) (by linarith)
    (by nlinarith)
  nlinarith

/-- Splitting at a crossing of the `x`-axis (the second coordinate). -/
theorem segOK_of_noCrossX (hp : 1 < p) {x y e s t : ℝ} (he : |e| ≤ 1) (hst : s ≤ t)
    (hx : 0 ≤ (x + s) * (x + t)) : SegOK p x y e s t := by
  rcases le_or_gt 0 ((y + e * s) * (y + e * t)) with hy | hy
  · exact segOK_of_noCross hp he hst hx hy
  have he0 : e ≠ 0 := by
    rintro rfl; simp at hy; nlinarith [sq_nonneg y]
  set c := -y / e with hc
  have hyc : y + e * c = 0 := by rw [hc]; field_simp; ring
  have hs' : y + e * s = e * (s - c) := by linear_combination hyc
  have ht' : y + e * t = e * (t - c) := by linear_combination hyc
  have hneg : (s - c) * (t - c) < 0 := by
    rw [hs', ht'] at hy
    have : 0 < e ^ 2 := by positivity
    nlinarith
  have hsc : s ≤ c := by
    by_contra h; have h := not_le.mp h; nlinarith
  have hct : c ≤ t := by
    by_contra h; have h := not_le.mp h; nlinarith
  refine SegOK.trans hct (segOK_of_noCross hp he hsc (prod_mid_left hsc hct hx) ?_)
    (segOK_of_noCross hp he hct (prod_mid_right hsc hct hx) ?_)
  · rw [hyc, mul_zero]
  · rw [hyc, zero_mul]

/-- The segment property holds on every interval of the line. -/
theorem segOK (hp : 1 < p) {x y e s t : ℝ} (he : |e| ≤ 1) (hst : s ≤ t) :
    SegOK p x y e s t := by
  rcases le_or_gt 0 ((x + s) * (x + t)) with hx | hx
  · exact segOK_of_noCrossX hp he hst hx
  have hsc : s ≤ -x := by by_contra h; have h := not_le.mp h; nlinarith
  have hct : -x ≤ t := by by_contra h; have h := not_le.mp h; nlinarith
  refine SegOK.trans hct (segOK_of_noCrossX hp he hsc (by simp)) (segOK_of_noCrossX hp he hct ?_)
  simp

/-! ## The zigzag property -/

theorem burkholderD_neg (x y e : ℝ) : burkholderD p (-x) (-y) e = -burkholderD p x y e := by
  simp only [burkholderD_eq, abs_neg, Real.sign_neg]
  ring

/-- **Burkholder's zigzag property** (Burkholder 1984): for every `p > 1`, along every direction
`(1, e)` with `|e| ≤ 1`, Burkholder's function lies below its tangent line with slope
`burkholderD p x y e`. -/
theorem burkholderZigzag (hp : 1 < p) : BurkholderZigzag p := by
  intro x y e h he
  rcases le_total 0 h with h0 | h0
  · have := (segOK (x := x) (y := y) hp he h0).1
    simpa using this
  · have := (segOK (p := p) (x := -x) (y := -y) hp he (neg_nonneg.mpr h0)).1
    simp only [add_zero, mul_zero, sub_zero, burkholderD_neg] at this
    rw [burkholderU_eq_quadG, burkholderU_eq_quadG] at this ⊢
    rw [show -x + -h = -(x + h) by ring, show -y + e * -h = -(y + e * h) by ring, abs_neg,
      abs_neg, abs_neg, abs_neg] at this
    linarith

/-- **Burkholder's sharp inequality from majorization alone.** With the zigzag property now
proved, `𝔼|g_N|^p ≤ (p* - 1)^p 𝔼|f_N|^p` rests only on `BurkholderMajorizes p`. -/
theorem integral_rpow_le_burkholder_of_majorizes {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : MeasureTheory.Measure Ω} {ℱ : MeasureTheory.Filtration ℕ m0}
    [MeasureTheory.IsFiniteMeasure μ] (hp : 1 < p) (hM : BurkholderMajorizes p)
    {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε)
    (hf : MeasureTheory.Martingale f ℱ μ)
    (hfp : ∀ n, MeasureTheory.MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ p ∂μ ≤ (pstar p - 1) ^ p * ∫ ω, |f N ω| ^ p ∂μ :=
  integral_rpow_le_burkholder hp hM (burkholderZigzag hp) hT hf hfp N

end MathlibExt.Probability.Martingale.BurkholderZigzag
