/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.LaplaceTransform.PositiveDensity
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Characteristic rates and age profiles in a unidirectional division cascade

The newborn matrix is lower bidiagonal. For positive hazards and staying probabilities, given
an Euler–Lotka root for every layer, the real frequencies at which this matrix is singular are
precisely those roots. In the biological model its rows are newborn renewal balances when the
discounted division fluxes converge. Lean assigns a nonintegrable transform the value zero;
that convention does not turn a divergent flux into a biological flux of zero. Layer indices in
`Fin J` start at zero, and only the nonnegative age ray is used in the layer transforms.
-/

@[expose] public section

namespace Biology.LayeredAge

open MeasureTheory Real Set Filter
open scoped Topology

/-- For a real division rate `b`, its division-age density at `a ≥ 0` is the hazard times
survival, `b(a) exp(-∫₀ᵃ b)`. The same formula extends it to negative arguments, which are
never integrated in a layer transform.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Definition 3. -/
noncomputable def divisionDensity (b : ℝ → ℝ) (a : ℝ) : ℝ :=
  b a * exp (-(∫ u in 0..a, b u))

/-- For a real division rate `b` and real frequency `r`, the layer transform is the integral
of `exp(-r a) b(a) exp(-∫₀ᵃ b)` over positive ages, with value zero if not integrable.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Hypothesis/Definition 4. -/
noncomputable def layerTransform (b : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), exp (-r * a) * divisionDensity b a

/-- The division-age density has total mass one. Only nonnegative ages enter the mass, so the
choice of continuous extension of the hazard to negative ages does not affect the result.

Hypothesis: `b` is continuous on the real line.
Hypothesis: the real constant `d` is positive.
Hypothesis: `d ≤ b(a)` at every nonnegative age `a`.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Definition 3 and Remark 5. -/
theorem layerTransform_zero {b : ℝ → ℝ} (hb : Continuous b) {d : ℝ} (hd : 0 < d)
    (hmin : ∀ a ≥ 0, d ≤ b a) : layerTransform b 0 = 1 := by
  let H (a : ℝ) := ∫ u in 0..a, b u
  have hH : Tendsto H atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop hd)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    have hle := intervalIntegral.integral_mono_on (μ := volume) ha
      (continuous_const.intervalIntegrable 0 a) (hb.intervalIntegrable 0 a)
      (fun u hu => hmin u hu.1)
    simpa [H, mul_comm] using hle
  have hlim : Tendsto (fun a => -exp (-H a)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_exp_neg_atTop_nhds_zero.comp hH).neg
  have hder (a : ℝ) : HasDerivAt (fun u => -exp (-H u)) (divisionDensity b a) a := by
    have h := ((hb.integral_hasStrictDerivAt 0 a).hasDerivAt.neg.exp).neg
    convert h using 1
    simp [divisionDensity, mul_comm]
  have hmass := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ => hder x)
    (fun x hx => mul_nonneg (hd.le.trans (hmin x hx.le)) (exp_pos _).le) hlim
  simpa [layerTransform, H] using hmass

/-- The sign of the real Euler–Lotka root `r` is the sign of `p - 1/2`, including the neutral
threshold and the absorbing last layer `p = 1`.

Hypothesis: `b` is a continuous real hazard.
Hypothesis: the real constant `d` is positive.
Hypothesis: `d ≤ b(a)` at all nonnegative ages.
Hypothesis: the staying probability `p` is positive.
Hypothesis: `2p F(r) = 1`, where `F` is the layer transform of `b`.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Remark 5. -/
theorem intrinsicRate_sign {b : ℝ → ℝ} (hb : Continuous b) {d p r : ℝ} (hd : 0 < d)
    (hmin : ∀ a ≥ 0, d ≤ b a) (hp : 0 < p) (hr : 2 * p * layerTransform b r = 1) :
    (r < 0 ∧ p < 1 / 2) ∨ (r = 0 ∧ p = 1 / 2) ∨ (0 < r ∧ 1 / 2 < p) := by
  have hzero := layerTransform_zero hb hd hmin
  have hs := strictAntiOn_laplaceIntegral (f := divisionDensity b)
    (fun a ha => mul_pos (hd.trans_le (hmin a ha.le)) (exp_pos _))
  have hi₀ := Integrable.of_integral_ne_zero (show layerTransform b 0 ≠ 0 by linarith)
  have hir := Integrable.of_integral_ne_zero (show layerTransform b r ≠ 0 by
    intro he
    rw [he, mul_zero] at hr
    exact zero_ne_one hr)
  rcases lt_trichotomy r 0 with h | rfl | h
  · have hlt : layerTransform b 0 < layerTransform b r := hs hir hi₀ h
    rw [hzero] at hlt
    exact Or.inl ⟨h, by nlinarith [mul_lt_mul_of_pos_left hlt hp]⟩
  · rw [hzero, mul_one] at hr
    exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
  · have hlt : layerTransform b r < layerTransform b 0 := hs hi₀ hir h
    rw [hzero] at hlt
    exact Or.inr (Or.inr ⟨h, by nlinarith [mul_lt_mul_of_pos_left hlt hp]⟩)

/-- For constant division rate `d`, the intrinsic rate `(2p-1)d` solves `2p F(r) = 1`.

Hypothesis: `d > 0`.
Hypothesis: `p > 0` (the calculation does not require the probability upper bound).

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2 and equation (8). -/
theorem eulerLotka_const {d p : ℝ} (hd : 0 < d) (hp : 0 < p) :
    2 * p * layerTransform (fun _ => d) ((2 * p - 1) * d) = 1 := by
  have h : ∀ a : ℝ, exp (-((2 * p - 1) * d) * a) * divisionDensity (fun _ => d) a =
      d * exp (-(2 * p * d) * a) := by
    intro a
    simp only [divisionDensity, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  have hneg : -(2 * p * d) < 0 := neg_lt_zero.mpr (by positivity)
  simp only [layerTransform, h, integral_const_mul, integral_exp_mul_Ioi hneg, mul_zero, exp_zero]
  field_simp

/-- Real roots `r,s` of the same layer's Euler–Lotka equation coincide.

Hypothesis: `b(a) > 0` for every positive age `a`.
Hypothesis: `p > 0`.
Hypothesis: `2p F(r) = 1`.
Hypothesis: `2p F(s) = 1`.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §2.2, Hypothesis/Definition 4, Remark 5. -/
theorem intrinsicRate_unique {b : ℝ → ℝ} {p r s : ℝ} (hb : ∀ a > 0, 0 < b a) (hp : 0 < p)
    (hr : 2 * p * layerTransform b r = 1) (hs : 2 * p * layerTransform b s = 1) : r = s := by
  have h : 0 < 2 * p := by positivity
  apply eq_of_laplaceIntegral_eq_of_ne_zero (f := divisionDensity b)
    (fun a ha => mul_pos (hb a ha) (exp_pos _)) (q := 1 / (2 * p)) (by positivity)
  · apply (eq_div_iff h.ne').2
    simpa [layerTransform, mul_comm] using hr
  · apply (eq_div_iff h.ne').2
    simpa [layerTransform, mul_comm] using hs

/-- For any finite number `J` of consecutive layers, rates `b`, staying probabilities `p` and
real `r`, the newborn boundary matrix has diagonal `1 - 2 pⱼ Fⱼ(r)`, entry
`-2(1-pₖ) Fₖ(r)` immediately below the `k`th diagonal entry, and zero elsewhere. In the
biological model the null-vector equation expresses the newborn renewal balances, with no
inflow into the first layer, when the discounted division densities contributing to the fluxes
are integrable on `(0,∞)`. Outside that domain the matrix is still defined, but a zero assigned
to a divergent integral cannot be interpreted as a finite division flux.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, equation (11). -/
noncomputable def newbornMatrix {J : ℕ} (b : Fin J → ℝ → ℝ) (p : Fin J → ℝ) (r : ℝ) :
    Matrix (Fin J) (Fin J) ℝ := Matrix.of fun j k =>
  if j = k then 1 - 2 * p j * layerTransform (b j) r
  else if j.val = k.val + 1 then -(2 * (1 - p k) * layerTransform (b k) r) else 0

/-- For finitely many layers the newborn matrix is singular at a real frequency `r` exactly
when `r` is one of the individual roots `λⱼ`. This algebraic equivalence uses the totalized
layer transforms; it does not assert convergence of every layer's flux at `r`. The zero-layer
case (neither side holds) and the allowance for tied roots are derived here.

Hypothesis: `bⱼ(a) > 0` for every layer and every positive age.
Hypothesis: `pⱼ > 0` in every layer.
Hypothesis: `2 pⱼ Fⱼ(λⱼ) = 1` for every layer.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, proof of Theorem 11, equation (11). -/
theorem det_newbornMatrix_eq_zero_iff {J : ℕ} {b : Fin J → ℝ → ℝ} {p l : Fin J → ℝ}
    (hb : ∀ j a, 0 < a → 0 < b j a) (hp : ∀ j, 0 < p j)
    (hl : ∀ j, 2 * p j * layerTransform (b j) (l j) = 1) (r : ℝ) :
    (newbornMatrix b p r).det = 0 ↔ r ∈ range l := by
  have htri : (newbornMatrix b p r).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hval : i.val < j.val := hij
    simp [newbornMatrix, ne_of_lt hij, show i.val ≠ j.val + 1 by omega]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  simp only [newbornMatrix, Matrix.of_apply, ite_true, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, intrinsicRate_unique (hb i) (hp i) (hl i) (by linarith)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, sub_eq_zero.mpr (hl i).symm⟩

/-- In a finite cascade, `λ꜀` is the greatest real frequency admitting a nonzero solution of
the algebraic newborn matrix equation. The case of a tied maximum is derived here; it does
not assert uniqueness of a biological eigenprofile. A renewal interpretation requires
convergence of the relevant discounted division fluxes.

Hypothesis: `bⱼ(a) > 0` in every layer at every positive age.
Hypothesis: `pⱼ > 0` in every layer.
Hypothesis: `2 pⱼ Fⱼ(λⱼ) = 1` in every layer.
Hypothesis: `c` is a layer and `λⱼ ≤ λ꜀` for every layer `j`.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, Hypothesis/Definition 7 and §3.1,
Theorem 11 (characteristic-value argument). -/
theorem leading_isGreatest {J : ℕ} {b : Fin J → ℝ → ℝ} {p l : Fin J → ℝ} (c : Fin J)
    (hb : ∀ j a, 0 < a → 0 < b j a) (hp : ∀ j, 0 < p j)
    (hl : ∀ j, 2 * p j * layerTransform (b j) (l j) = 1) (hc : ∀ j, l j ≤ l c) :
    IsGreatest {r | ∃ v ≠ 0, (newbornMatrix b p r).mulVec v = 0} (l c) := by
  have h (r : ℝ) : (∃ v ≠ 0, (newbornMatrix b p r).mulVec v = 0) ↔ r ∈ range l :=
    Matrix.exists_mulVec_eq_zero_iff.trans (det_newbornMatrix_eq_zero_iff hb hp hl r)
  refine ⟨(h _).2 ⟨c, rfl⟩, ?_⟩
  intro r hr
  obtain ⟨j, rfl⟩ := (h r).1 hr
  exact hc j

/-- With hazard `b`, real rate `r` and newborn density `v`, the separated age profile is
`v exp(-r a - ∫₀ᵃ b)`. Only nonnegative ages have biological meaning.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, equation (10). -/
noncomputable def ageProfile (b : ℝ → ℝ) (r v a : ℝ) : ℝ :=
  v * exp (-r * a - ∫ u in 0..a, b u)

/-- For any real rate `r` and newborn density `v`, the age profile takes value `v` at birth
and solves `N' = -(r+b)N` at each real age.

Hypothesis: `b` is continuous on the real line; on nonnegative ages the identity holds for
any continuous extension of the biological hazard.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, equations (3) and (10). -/
theorem ageProfile_solves {b : ℝ → ℝ} (hb : Continuous b) (r v : ℝ) :
    ageProfile b r v 0 = v ∧ ∀ a, HasDerivAt (ageProfile b r v)
      (-(r + b a) * ageProfile b r v a) a := by
  refine ⟨by simp [ageProfile], fun a => ?_⟩
  have h := (((hasDerivAt_const_mul (-r) (x := a)).sub
    (hb.integral_hasStrictDerivAt 0 a).hasDerivAt).exp).const_mul v
  convert h using 1
  · rfl
  · change -(r + b a) * (v * exp (-r * a - ∫ u in 0..a, b u)) =
      v * (exp (-r * a - ∫ u in 0..a, b u) * (-r - b a))
    ring

/-- For any real hazard `b`, frequency `r` and newborn amplitude `v`, the integrated division
flux of the separated profile is `v F(r)`. Both integrals use the zero convention outside
the Bochner convergence domain.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, equations (10)–(11). -/
theorem integral_division_ageProfile (b : ℝ → ℝ) (r v : ℝ) :
    ∫ a in Ioi (0 : ℝ), b a * ageProfile b r v a = v * layerTransform b r := by
  rw [layerTransform, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun a _ => ?_
  simp only [ageProfile, divisionDensity, sub_eq_add_neg, exp_add]
  ring

/-- For adjacent layers `i` and `i+1`, the newborn amplitude in the receiving layer at real
frequency `r` is the preceding amplitude times `2(1-pᵢ)Fᵢ(r)/(1-2pᵢ₊₁Fᵢ₊₁(r))`.

Hypothesis: the receiving hazard is positive at every positive age.
Hypothesis: the receiving staying probability is positive.
Hypothesis: `2pᵢ₊₁ Fᵢ₊₁(s) = 1`.
Hypothesis: `s ≠ r`.
Hypothesis: the newborn vector `v` solves the coupled boundary equation at `r`.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, equations (11)–(12). -/
theorem next_newborn_amplitude {n : ℕ} {b : Fin (n + 1) → ℝ → ℝ} {p v : Fin (n + 1) → ℝ}
    (i : Fin n) {s r : ℝ} (hb : ∀ a > 0, 0 < b i.succ a) (hp : 0 < p i.succ)
    (hs : 2 * p i.succ * layerTransform (b i.succ) s = 1) (hsr : s ≠ r)
    (hv : (newbornMatrix b p r).mulVec v = 0) :
    v i.succ = (2 * (1 - p i.castSucc) * layerTransform (b i.castSucc) r * v i.castSucc) /
      (1 - 2 * p i.succ * layerTransform (b i.succ) r) := by
  let D := 1 - 2 * p i.succ * layerTransform (b i.succ) r
  let L := 2 * (1 - p i.castSucc) * layerTransform (b i.castSucc) r
  have hd : D ≠ 0 := by
    intro h
    exact hsr (intrinsicRate_unique hb hp hs (by dsimp [D] at h; linarith))
  have hsc : i.succ ≠ i.castSucc := by
    intro he
    have h := congrArg Fin.val he
    change i.val + 1 = i.val at h
    omega
  have hterm (k : Fin (n + 1)) : newbornMatrix b p r i.succ k * v k =
      (if k = i.succ then D * v i.succ else 0) +
      (if k = i.castSucc then -L * v i.castSucc else 0) := by
    by_cases hk : k = i.succ
    · subst k
      simp [newbornMatrix, D, hsc]
    by_cases hk' : k = i.castSucc
    · subst k
      simp [newbornMatrix, L, hsc, hsc.symm]
    have hn : i.succ.val ≠ k.val + 1 := by
      intro he
      apply hk'
      apply Fin.ext
      change i.val + 1 = k.val + 1 at he
      exact (Nat.add_right_cancel he).symm
    simp only [newbornMatrix, Matrix.of_apply, ite_eq_right (Ne.symm hk), ite_eq_right hn,
      zero_mul, ite_eq_right hk, ite_eq_right hk', add_zero]
  have hrow : ∑ k, newbornMatrix b p r i.succ k * v k = 0 := congrFun hv i.succ
  simp_rw [hterm] at hrow
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hrow
  change v i.succ = L * v i.castSucc / D
  apply (eq_div_iff hd).2
  linear_combination hrow

/-- The separated age profile belonging to a newborn boundary vector at `λ꜀` is zero at
every age in each layer strictly upstream of `c`.

Hypothesis: all layer hazards are positive at positive ages.
Hypothesis: all staying probabilities are positive.
Hypothesis: `2 pⱼ Fⱼ(λⱼ) = 1` in every layer.
Hypothesis: `λⱼ < λ꜀` whenever `j < c`.
Hypothesis: the newborn vector solves the boundary equation at `λ꜀`.
Hypothesis: the evaluated layer `i` lies strictly before `c`.

Sources: Clément, Robin and Yvinec, arXiv:1712.05372, §3.1, equations (10)–(12). -/
theorem ageProfile_eq_zero_before_leading {J : ℕ} {b : Fin J → ℝ → ℝ} {p l : Fin J → ℝ}
    (c : Fin J) (hb : ∀ j a, 0 < a → 0 < b j a) (hp : ∀ j, 0 < p j)
    (hl : ∀ j, 2 * p j * layerTransform (b j) (l j) = 1)
    (hc : ∀ j < c, l j < l c) {v : Fin J → ℝ} (hv : (newbornMatrix b p (l c)).mulVec v = 0)
    {i : Fin J} (hi : i < c) (a : ℝ) : ageProfile (b i) (l c) (v i) a = 0 := by
  let M := newbornMatrix b p (l c)
  have hz (n : ℕ) : ∀ j : Fin J, j.val = n → j < c → v j = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro j hj hjc
      have hsum : ∑ k, M j k * v k = M j j * v j := by
        apply Finset.sum_eq_single j
        · intro k _ hkj
          rcases lt_or_gt_of_ne hkj with h | h
          · have hvk := ih k.val (by simpa [← hj] using (show k.val < j.val from h)) k rfl
                (h.trans hjc)
            rw [hvk, mul_zero]
          · have hval : j.val < k.val := h
            simp [M, newbornMatrix, h.ne, show j.val ≠ k.val + 1 by omega]
        · simp
      have hrow : (∑ k, M j k * v k) = 0 := congrFun hv j
      rw [hsum] at hrow
      apply (mul_eq_zero.mp hrow).resolve_left
      intro hzero
      have hroot : 2 * p j * layerTransform (b j) (l c) = 1 := by
        have hdiag : 1 - 2 * p j * layerTransform (b j) (l c) = 0 := by
          simpa [M, newbornMatrix] using hzero
        linarith
      exact (hc j hjc).ne (intrinsicRate_unique (hb j) (hp j) (hl j) hroot)
  simp [ageProfile, hz i.val i rfl hi]

end Biology.LayeredAge
