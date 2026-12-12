/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classification of expansion waves by the velocity ratio

The input speed is the selected expansion speed, not the speed of an arbitrary traveling
solution. The Fisher speed is meaningful for positive low-density growth; a strong Allee
front is classified separately, without dividing by a fictitious Fisher speed. The threshold
belongs to the fully pushed class, but at equality the leading-edge fluctuation weight is
constant, not integrable.

For the cubic Allee example we also evaluate the two perturbative fluctuation coefficients
with constant demographic and genetic noise and no migration noise. We use the integrals in
normalized density coordinates, not a finite-population stochastic process.

Sources: G. Birzu, O. Hallatschek and K. S. Korolev, “Fluctuations uncover a distinct class of
traveling waves”, PNAS (2018), https://doi.org/10.1073/pnas.1715737115 and its SI Appendix.
-/

@[expose] public section

namespace Biology.ExpansionWave

open Real MeasureTheory

/-- The three regimes of a range expansion: pulled, semipushed, and fully pushed.

Sources: Birzu, Hallatschek and Korolev (2018), Eq. 7 and surrounding text,
https://doi.org/10.1073/pnas.1715737115. -/
inductive Regime where
  | pulled
  | semipushed
  | fullyPushed
  deriving DecidableEq

/-- The upper endpoint `3 / (2 √2)` of the open interval of semipushed velocity ratios.

Sources: Birzu, Hallatschek and Korolev (2018), Eq. 7, https://doi.org/10.1073/pnas.1715737115. -/
noncomputable def criticalRatio : ℝ := 3 / (2 * √2)

private lemma critical_sq : criticalRatio ^ 2 = 9 / 8 := by
  rw [criticalRatio, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma critical_gt_one : 1 < criticalRatio := by
  have h : 0 < criticalRatio := by unfold criticalRatio; positivity
  nlinarith [critical_sq]

/-- The Fisher expression `2 √(D r)` for diffusion `D` and the per-capita growth `r` at
zero density. It represents a positive linear spreading speed only when `D, r > 0`.

Sources: Birzu, Hallatschek and Korolev (2018), Eq. 2, https://doi.org/10.1073/pnas.1715737115. -/
noncomputable def fisherSpeed (D r : ℝ) : ℝ := 2 * √(D * r)

/-- **Classification of expansion waves by the velocity ratio.** For positive diffusion `D`
and positive selected speed `v`, negative low-density growth `r` means fully pushed. For
`r > 0`, write `f = 2 √(D r)`: the wave is pulled at `v = f`, semipushed at
`1 < v/f < 3/(2 √2)`, and fully pushed at `v/f ≥ 3/(2 √2)`. No regime is assigned for
nonpositive `D` or `v`, zero `r`, or positive `r` and `v < f`.

Sources: Birzu, Hallatschek and Korolev (2018), Eqs. 2, 7 and the subsequent strong Allee case,
https://doi.org/10.1073/pnas.1715737115. -/
noncomputable def classify (D r v : ℝ) : Option Regime :=
  if 0 < D ∧ 0 < v then
    if r < 0 then some .fullyPushed
    else if 0 < r ∧ fisherSpeed D r ≤ v then
      if v = fisherSpeed D r then some .pulled
      else if v / fisherSpeed D r < criticalRatio then some .semipushed else some .fullyPushed
    else none
  else none

/-- For `D, r > 0` and `v ≥ f = 2 √(D r)`, the three classifications are equivalent to
`v = f`, `1 < v/f < 3/(2 √2)`, and `3/(2 √2) ≤ v/f`, respectively.

Sources: Birzu, Hallatschek and Korolev (2018), Eqs. 2 and 7,
https://doi.org/10.1073/pnas.1715737115. -/
theorem classify_iff {D r v : ℝ} (hD : 0 < D) (hr : 0 < r) (hv : fisherSpeed D r ≤ v) :
    (classify D r v = some .pulled ↔ v = fisherSpeed D r) ∧
    (classify D r v = some .semipushed ↔ 1 < v / fisherSpeed D r ∧
      v / fisherSpeed D r < criticalRatio) ∧
    (classify D r v = some .fullyPushed ↔ criticalRatio ≤ v / fisherSpeed D r) := by
  have hf : 0 < fisherSpeed D r := by unfold fisherSpeed; positivity
  have hv' := hf.trans_le hv
  rcases hv.eq_or_lt with he | he
  · subst v
    simp [classify, hD, hr, hr.not_gt, hf, hf.ne', critical_gt_one.not_ge]
  · have hq : 1 < v / fisherSpeed D r := (one_lt_div hf).2 he
    by_cases ht : v / fisherSpeed D r < criticalRatio
    · simp [classify, hD, hv', hr, hr.not_gt, hv, he.ne', hq, ht, ht.not_ge]
    · simp [classify, hD, hv', hr, hr.not_gt, hv, he.ne', hq, ht, le_of_not_gt ht]

/-- For positive diffusion and a positive invasion speed, negative growth at zero density
puts the wave in the fully pushed class, with no linear-speed ratio required.

Sources: Birzu, Hallatschek and Korolev (2018), text after Eq. 7,
https://doi.org/10.1073/pnas.1715737115. -/
theorem classify_of_negative_growth {D r v : ℝ} (hD : 0 < D) (hr : r < 0) (hv : 0 < v) :
    classify D r v = some .fullyPushed := by simp [classify, hD, hr, hv]

/-- The larger leading-edge decay rate `k = v/(2D) (1 + √(1 − f²/v²))` for Fisher
speed `f`, used on `D > 0`, `v ≥ f > 0`. Outside this domain this is a total real expression.

Sources: Birzu, Hallatschek and Korolev (2018), text following Eq. 6,
https://doi.org/10.1073/pnas.1715737115. -/
noncomputable def edgeRate (D f v : ℝ) : ℝ := v / (2 * D) * (1 + √(1 - f ^ 2 / v ^ 2))

/-- For `D > 0` and `v ≥ f > 0`, the exponent `2v/D − 3k` of the leading-edge
fluctuation weight vanishes exactly at `v/f = 3/(2 √2)`.

Sources: Birzu, Hallatschek and Korolev (2018), Eqs. 6–7,
https://doi.org/10.1073/pnas.1715737115. -/
theorem edgeBalance_iff {D f v : ℝ} (hD : 0 < D) (hf : 0 < f) (hv : f ≤ v) :
    2 * v / D - 3 * edgeRate D f v = 0 ↔ v / f = criticalRatio := by
  have hp := hf.trans_le hv
  have hrad : 0 ≤ 1 - f ^ 2 / v ^ 2 := by
    apply sub_nonneg.mpr
    rw [div_le_one (sq_pos_of_pos hp)]
    exact (sq_le_sq₀ hf.le hp.le).2 hv
  let s := √(1 - f ^ 2 / v ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 1 - f ^ 2 / v ^ 2 := Real.sq_sqrt hrad
  have hex : 2 * v / D - 3 * edgeRate D f v = v / (2 * D) * (1 - 3 * s) := by
    unfold edgeRate s
    ring
  rw [hex, mul_eq_zero, or_iff_right (by positivity : v / (2 * D) ≠ 0)]
  have hq : 0 < v / f := div_pos hp hf
  have hc : 0 < criticalRatio := zero_lt_one.trans critical_gt_one
  rw [← sq_eq_sq₀ hq.le hc.le, critical_sq, div_pow]
  field_simp [hp.ne'] at hsq
  rw [div_eq_div_iff (pow_ne_zero 2 hf.ne') (by norm_num)]
  constructor
  · intro h
    have h' : s = 1 / 3 := by linarith
    rw [h'] at hsq
    linarith
  · intro h
    have hs' : (s ^ 2 - (1/3 : ℝ) ^ 2) * v ^ 2 = 0 := by linarith only [hsq, h]
    have := (mul_eq_zero.mp hs').resolve_right (pow_ne_zero 2 hp.ne')
    nlinarith

/-- For `D > 0` and `v ≥ f > 0`, the exponential leading-edge weight
`exp((2v/D − 3k)z)` is integrable on the positive half-line exactly when `v/f > 3/(2√2)`.
In particular, equality is not in the integrable range.

Sources: Birzu, Hallatschek and Korolev (2018), discussion of the integrands in Eqs. 5–7,
https://doi.org/10.1073/pnas.1715737115. -/
theorem integrable_edgeWeight_iff {D f v : ℝ} (hD : 0 < D) (hf : 0 < f) (hv : f ≤ v) :
    MeasureTheory.IntegrableOn (fun z : ℝ => exp ((2 * v / D - 3 * edgeRate D f v) * z))
      (Set.Ioi 0) ↔ criticalRatio < v / f := by
  have hp := hf.trans_le hv
  let s := √(1 - f ^ 2 / v ^ 2)
  have hs : 0 ≤ s := sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - f ^ 2 / v ^ 2 := by
    apply sq_sqrt
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hp)]
    exact (sq_le_sq₀ hf.le hp.le).2 hv
  let a := 2 * v / D - 3 * edgeRate D f v
  have hi : MeasureTheory.IntegrableOn (fun z : ℝ => exp (a * z)) (Set.Ioi 0) ↔ a < 0 := by
    refine ⟨fun h => ?_, fun ha => integrableOn_exp_mul_Ioi ha 0⟩
    by_contra! ha
    have h1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi 0) := by
      apply h.mono' aestronglyMeasurable_const
      filter_upwards [MeasureTheory.ae_restrict_mem (μ := MeasureTheory.volume)
        (measurableSet_Ioi (a := (0 : ℝ)))] with z hz
      simpa using one_le_exp (mul_nonneg ha (show 0 < z from hz).le)
    simp [MeasureTheory.integrableOn_const_iff, Real.volume_Ioi] at h1
  apply hi.trans
  have hex : a = v / (2 * D) * (1 - 3 * s) := by unfold a edgeRate s; ring
  have hpos : 0 < v / (2 * D) := by positivity
  calc
    a < 0 ↔ 1 - 3 * s < 0 := by rw [hex]; simp [mul_neg_iff, hpos, hpos.not_gt]
    _ ↔ (1 / 3 : ℝ) ^ 2 < s ^ 2 := by
      rw [sq_lt_sq₀ (by norm_num) hs]; constructor <;> intro h <;> linarith
    _ ↔ f ^ 2 / v ^ 2 < 8 / 9 := by rw [hs2]; constructor <;> intro h <;> linarith
    _ ↔ criticalRatio < v / f := by
      rw [← sq_lt_sq₀ (zero_lt_one.trans critical_gt_one).le (div_pos hp hf).le, critical_sq,
        div_pow, div_lt_div_iff₀ (sq_pos_of_pos hp) (by norm_num),
        div_lt_div_iff₀ (by norm_num) (sq_pos_of_pos hf)]
      constructor <;> intro h <;> linarith

/-- The selected speed formula for cooperative growth `r(n)=r₀(1−n/N)(1+B n/N)`:
`2 √(D r₀)` for `B ≤ 2`, and `√(D r₀ B/2)(1+2/B)` otherwise. Its physical inputs are
`D,r₀ > 0` and `B ≥ 0`. This defines the speed law, not selection by a PDE initial condition.

Sources: Birzu, Hallatschek and Korolev (2018), Eq. 3 and SI Eqs. S16–S17,
https://doi.org/10.1073/pnas.1715737115. -/
noncomputable def cooperativeSpeed (D r B : ℝ) : ℝ :=
  if B ≤ 2 then fisherSpeed D r else √(D * r * B / 2) * (1 + 2 / B)

/-- With `D,r > 0`, the cooperative speed law is pulled for `B ≤ 2`, semipushed for
`2 < B < 4` and fully pushed for `4 ≤ B`. The algebraic statement includes negative `B`
in the first branch; the source uses nonnegative cooperativity.

Sources: Birzu, Hallatschek and Korolev (2018), Eqs. 3, 7 and SI Eqs. S16–S17, section XII,
https://doi.org/10.1073/pnas.1715737115. -/
theorem classify_cooperativeSpeed {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (B : ℝ) :
    classify D r (cooperativeSpeed D r B) =
      some (if B ≤ 2 then .pulled else if B < 4 then .semipushed else .fullyPushed) := by
  by_cases hB : B ≤ 2
  · simpa [cooperativeSpeed, hB] using ((classify_iff hD hr le_rfl).1.mpr rfl)
  have hb : 2 < B := lt_of_not_ge hB
  have hb0 : 0 < B := by linarith
  let f := fisherSpeed D r
  let v := cooperativeSpeed D r B
  have hf : 0 < f := by unfold f fisherSpeed; positivity
  have hv : 0 < v := by simp only [v, cooperativeSpeed, hB, ↓reduceIte]; positivity
  have hf2 : f ^ 2 = 4 * (D * r) := by
    dsimp only [f, fisherSpeed]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hq : 0 < v / f := div_pos hv hf
  have hq2 : (v / f) ^ 2 = (B + 2) ^ 2 / (8 * B) := by
    rw [div_pow, hf2]
    simp only [v, cooperativeSpeed, hB, ↓reduceIte, mul_pow, Real.sq_sqrt (by positivity :
      0 ≤ D * r * B / 2)]
    field_simp
    ring
  have h1 : 1 < v / f := by
    apply (sq_lt_sq₀ zero_le_one hq.le).mp
    rw [hq2, lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]
  have hcrit : v / f < criticalRatio ↔ B < 4 := by
    rw [← sq_lt_sq₀ hq.le (zero_lt_one.trans critical_gt_one).le, hq2, critical_sq,
      div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hprod : (B - 1) * (B - 4) < 0 ↔ B < 4 := by
      simp [mul_neg_iff, show 0 < B - 1 by linarith, show ¬ B - 1 < 0 by linarith]
    refine Iff.trans ?_ hprod
    constructor <;> intro h <;> linarith only [h]
  have hs := classify_iff hD hr ((one_lt_div hf).mp h1).le
  by_cases h4 : B < 4
  · simpa [hB, h4] using hs.2.1.mpr ⟨h1, hcrit.mpr h4⟩
  · simpa [hB, h4] using hs.2.2.mpr (le_of_not_gt (fun h => h4 (hcrit.mp h)))

/-- The normalized cubic Allee front profile `u(z) = 1/(1+exp(kz))`; the physical inverse
width is `k = √(g₀/(2D))` for positive growth scale `g₀` and diffusion `D`.

Sources: Birzu, Hallatschek and Korolev (2018), SI Eq. S15,
https://doi.org/10.1073/pnas.1715737115. -/
noncomputable def cubicProfile (k z : ℝ) : ℝ := Real.sigmoid (-(k * z))

private lemma profile_deriv (k z : ℝ) : HasDerivAt (cubicProfile k)
    (-k * cubicProfile k z * (1 - cubicProfile k z)) z := by
  have hlin : HasDerivAt (fun t : ℝ => -(k * t)) (-k) z := by
    simpa only [← neg_mul, mul_one] using! (hasDerivAt_id' z).const_mul (-k)
  unfold cubicProfile
  simpa only [Function.comp_def, mul_assoc, mul_comm, mul_left_comm] using!
    (Real.hasDerivAt_sigmoid (-(k * z))).comp z hlin

private lemma cubic_speedFactor {D : ℝ} (hD : 0 < D) (g : ℝ) :
    √(g * D / 2) = D * √(g / (2 * D)) := by
  rw [show g * D / 2 = D ^ 2 * (g / (2 * D)) by field_simp,
    sqrt_mul (sq_nonneg D), sqrt_sq hD.le]

/-- With `D,g > 0` and any relative Allee threshold `θ = n∗/N`, the cubic profile
`u = 1/(1+exp(kz))`, `k = √(g/(2D))`, solves `D u'' + v u' + g u(1−u)(u−θ) = 0` at
`v = √(gD/2)(1−2θ)`. Positive speed requires `θ < 1/2`; this is a profile equation,
not a claim that every algebraic front is the selected front.

Sources: Birzu, Hallatschek and Korolev (2018), SI Eqs. S14–S15,
https://doi.org/10.1073/pnas.1715737115. -/
theorem cubicProfile_velocity {D g : ℝ} (hD : 0 < D) (hg : 0 < g) (θ z : ℝ) :
    let u := cubicProfile (√(g / (2 * D)))
    D * deriv (deriv u) z + √(g * D / 2) * (1 - 2 * θ) * deriv u z +
      g * u z * (1 - u z) * (u z - θ) = 0 := by
  let k := √(g / (2 * D))
  let u := cubicProfile k
  have hk2 : k ^ 2 = g / (2 * D) := Real.sq_sqrt (by positivity)
  have hrel : g = 2 * D * k ^ 2 := by field_simp at hk2; linarith
  have hs : √(g * D / 2) = D * k := cubic_speedFactor hD g
  have hd (x : ℝ) := profile_deriv k x
  have hd' : deriv u = fun x => -k * u x * (1 - u x) := funext fun x => (hd x).deriv
  have hdd : deriv (fun x => -k * u x * (1 - u x)) z =
      -k * (-k * u z * (1 - u z)) * (1 - u z) +
        (-k * u z) * -(-k * u z * (1 - u z)) :=
    (((hd z).const_mul (-k)).mul ((hd z).const_sub 1)).deriv
  change D * deriv (deriv u) z + √(g * D / 2) * (1 - 2 * θ) * deriv u z +
    g * u z * (1 - u z) * (u z - θ) = 0
  rw [hd', hdd, hs, hrel]
  ring

/-- Classify the right-moving cubic Allee expansion with diffusion `D`, growth scale `g`
and relative Allee threshold `θ`. Return no class unless `D,g > 0` and `θ < 1/2`.
The selected branch is pulled for `θ ≤ −1/2`. Otherwise let `k = √(g/(2D))` and
`v = √(gD/2)(1−2θ)`; classify it as semipushed for `2v > 3Dk` and fully pushed otherwise.
This test uses the profile rather than a Fisher ratio, including at `θ = 0`.

Sources: Birzu, Hallatschek and Korolev (2018), Eqs. 6–7, SI Eq. S15, Table 1 and section XII,
https://doi.org/10.1073/pnas.1715737115. -/
noncomputable def classifyCubic (D g θ : ℝ) : Option Regime :=
  if 0 < D ∧ 0 < g ∧ θ < 1 / 2 then
    if θ ≤ -(1 / 2) then some .pulled else
      let k := √(g / (2 * D))
      let v := √(g * D / 2) * (1 - 2 * θ)
      if 3 * D * k < 2 * v then some .semipushed else some .fullyPushed
  else none

/-- For `D,g > 0` and `θ < 1/2`, the cubic expansion is pulled for `θ ≤ −1/2`, semipushed
for `−1/2 < θ < −1/4`, and fully pushed for `−1/4 ≤ θ < 1/2`. This last interval includes
zero edge growth (`θ = 0`), where the generic positive-growth ratio does not apply.

Sources: Birzu, Hallatschek and Korolev (2018), SI Eq. S15, Table 1 and section XII;
the boundary convention is Eq. 7 of the main text, https://doi.org/10.1073/pnas.1715737115. -/
theorem classifyCubic_eq {D g θ : ℝ} (hD : 0 < D) (hg : 0 < g) (hθ : θ < 1 / 2) :
    classifyCubic D g θ =
      some (if θ ≤ -(1 / 2) then .pulled
        else if θ < -(1 / 4) then .semipushed else .fullyPushed) := by
  let k := √(g / (2 * D))
  have hk : 0 < k := by dsimp [k]; positivity
  have hcut : 3 * D * k < 2 * (√(g * D / 2) * (1 - 2 * θ)) ↔ θ < -(1 / 4) := by
    rw [show √(g * D / 2) = D * k from cubic_speedFactor hD g,
      show 3 * D * k = (D * k) * 3 by ring,
      show 2 * (D * k * (1 - 2 * θ)) = (D * k) * (2 * (1 - 2 * θ)) by ring,
      mul_lt_mul_iff_right₀ (mul_pos hD hk)]
    constructor <;> intro h <;> linarith
  by_cases hp : θ ≤ -(1 / 2)
  · simp only [classifyCubic, hD, hg, hθ, hp, true_and, ↓reduceIte]
  · simp only [classifyCubic, hD, hg, hθ, hp, true_and, ↓reduceIte, ← hcut]
    split <;> rfl

private noncomputable abbrev betaMoment (a b : ℝ) : ℝ := (Complex.betaIntegral a b).re

/-- The cubic front diffusion and rate of heterozygosity loss, in that order, in the
first-order perturbation formula with constant noise amplitudes `γn, γf` and no migration
noise. Set `θ = n∗/N`, `x = −2θ`, `k = √(g/(2D))`. With `M(a,b)` the Euler beta integral,
the diffusion is `γn M(1−2x,4+2x)/(2Nk M(1−x,3+x)²)`, and the diversity loss is
`γf k M(1−2x,2+2x)/(N M(1−x,1+x)²)`. These are the density-coordinate integrals for
`D,g,N > 0` and `−1/4 < θ < 1/2`; outside that range the total expressions do not assert
convergence. Unlike their trigonometric forms, both integrals are regular at `θ = 0, 1/4`.

Sources: Birzu, Hallatschek and Korolev (2018), Eq. 5; SI Eqs. S15, S36, S82, S120,
https://doi.org/10.1073/pnas.1715737115. -/
noncomputable def cubicFluctuations (D g N γn γf θ : ℝ) : ℝ × ℝ :=
  let k := √(g / (2 * D))
  let x := -2 * θ
  let moment (a b : ℝ) := (Complex.betaIntegral a b).re
  (γn / (2 * N * k) * moment (1 - 2 * x) (2 * x + 4) / moment (1 - x) (x + 3) ^ 2,
   γf * k / N * moment (1 - 2 * x) (2 * x + 2) / moment (1 - x) (x + 1) ^ 2)

private lemma beta_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaMoment a b = Gamma a * Gamma b / Gamma (a + b) := by
  rw [betaMoment, Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb, ← Complex.ofReal_add,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

-- The four shifted beta integrals share the same reflection factor. The first one is
-- used only for x > −1; its doubled argument may lie below −1 in the strong Allee case.
private lemma beta_values {x : ℝ} (hl : -2 < x) (hu : x < 1) (hx : x ≠ 0) (h1 : x + 1 ≠ 0) :
    let m := x * π / sin (π * x)
    (0 < x + 1 → betaMoment (1 - x) (x + 1) = m) ∧
    betaMoment (1 - x) (x + 2) = (x + 1) / 2 * m ∧
    betaMoment (1 - x) (x + 3) = (x + 2) * (x + 1) / 6 * m ∧
    betaMoment (1 - x) (x + 4) = (x + 3) * (x + 2) * (x + 1) / 24 * m := by
  dsimp only
  have hm : Gamma (1 - x) * Gamma (x + 1) = x * π / sin (π * x) := by
    rw [Gamma_add_one hx, mul_left_comm, mul_comm (Gamma (1 - x)), Gamma_mul_Gamma_one_sub]
    ring
  have g2 : Gamma (x + 2) = (x + 1) * Gamma (x + 1) := by
    convert Gamma_add_one h1 using 1
    ring_nf
  have g3 : Gamma (x + 3) = (x + 2) * Gamma (x + 2) := by
    convert Gamma_add_one (by linarith : x + 2 ≠ 0) using 1
    ring_nf
  have g4 : Gamma (x + 4) = (x + 3) * Gamma (x + 3) := by
    convert Gamma_add_one (by linarith : x + 3 ≠ 0) using 1
    ring_nf
  have hp0 : 0 < 1 - x := by linarith
  refine ⟨fun hp => ?_, ?_, ?_, ?_⟩
  · rw [beta_gamma hp0 hp, show 1 - x + (x + 1) = 2 by ring]
    norm_num [Real.Gamma_ofNat_eq_factorial, hm]
  · rw [beta_gamma hp0 (by linarith : 0 < x + 2), show 1 - x + (x + 2) = 3 by ring, g2, ← hm]
    norm_num [Real.Gamma_ofNat_eq_factorial]
    ring
  · rw [beta_gamma hp0 (by linarith : 0 < x + 3), show 1 - x + (x + 3) = 4 by ring, g3, g2, ← hm]
    norm_num [Real.Gamma_ofNat_eq_factorial]
    ring
  · rw [beta_gamma hp0 (by linarith : 0 < x + 4), show 1 - x + (x + 4) = 5 by ring,
      g4, g3, g2, ← hm]
    norm_num [Real.Gamma_ofNat_eq_factorial]
    ring

private lemma trig_regular {x : ℝ} (hl : -1 < x) (hu : x < 1 / 2) (hx : x ≠ 0)
    (hm : x ≠ -(1 / 2)) : sin (π * x) ≠ 0 ∧ cos (π * x) ≠ 0 := by
  have hp := Real.pi_pos
  have hlo : -π < π * x := by nlinarith [mul_pos hp (sub_pos.mpr hl)]
  have hhi : π * x < π / 2 := by nlinarith [mul_pos hp (sub_pos.mpr hu)]
  constructor
  · rcases lt_or_gt_of_ne hx with h | h
    · exact (sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hp h) hlo).ne
    · exact (sin_pos_of_pos_of_lt_pi (mul_pos hp h) (by linarith)).ne'
  · rcases lt_or_gt_of_ne hm with h | h
    · rw [← cos_neg (π * x)]
      exact (cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [mul_pos hp (sub_pos.mpr h)])
        (by linarith)).ne
    · apply (cos_pos_of_mem_Ioo ⟨?_, hhi⟩).ne'
      nlinarith [mul_pos hp (sub_pos.mpr h)]

/-- For `D,g,N > 0`, `−1/4 < θ < 1/2`, `θ ≠ 0`, and `θ ≠ 1/4`, let `k = √(g/(2D))`.
With constant noise multipliers `γn, γf` (physically nonnegative) and no migration noise,
the cubic front diffusion and heterozygosity-loss rate are, respectively,

* `Df = [3γn/(16πNk)] [(1−4θ)(3−4θ)/(θ(1−2θ)(1−θ)²)] tan(2πθ)` (S82);
* `Λ = [γf k/(4πN)] [(1−4θ)/θ] tan(2πθ)` (S120).

The strict lower bound excludes the logarithmically divergent threshold.

Sources: Birzu, Hallatschek and Korolev (2018), SI Eqs. S82 and S120,
https://doi.org/10.1073/pnas.1715737115. -/
theorem cubicFluctuations_eq {D g N θ : ℝ} (hD : 0 < D) (hg : 0 < g) (hN : 0 < N)
    (hl : -(1 / 4) < θ) (hu : θ < 1 / 2) (hz : θ ≠ 0) (hq : θ ≠ 1 / 4) (γn γf : ℝ) :
    cubicFluctuations D g N γn γf θ =
      (3 * γn / (16 * π * N) * √(2 * D / g) *
          ((1 - 4 * θ) * (3 - 4 * θ) / (θ * (1 - 2 * θ) * (1 - θ) ^ 2)) * tan (2 * π * θ),
       γf / (4 * π * N) * √(g / (2 * D)) * ((1 - 4 * θ) / θ) * tan (2 * π * θ)) := by
  let x := -2 * θ
  have hx : x ≠ 0 := mul_ne_zero (by norm_num) hz
  have hl' : -1 < x := by dsimp [x]; linarith
  have hu' : x < 1 / 2 := by dsimp [x]; linarith
  have hm : x ≠ -(1 / 2) := by
    intro h
    apply hq
    dsimp [x] at h
    linarith
  obtain ⟨hs, hc⟩ := trig_regular hl' hu' hx hm
  obtain ⟨h1, -, h3, -⟩ := beta_values (by linarith only [hl'] : -2 < x) (by linarith) hx
    (by linarith)
  obtain ⟨-, h2, -, h4⟩ := beta_values (by linarith only [hl'] : -2 < 2 * x) (by linarith)
    (mul_ne_zero (by norm_num) hx) (fun h => hm (by linarith))
  have hs2 : sin (π * (2 * x)) = 2 * sin (π * x) * cos (π * x) := by
    rw [show π * (2 * x) = 2 * (π * x) by ring, sin_two_mul]
  have ht : tan (2 * π * θ) = -(sin (π * x) / cos (π * x)) := by
    rw [show 2 * π * θ = -(π * x) by dsimp [x]; ring, tan_neg, tan_eq_sin_div_cos]
  have hinv : √(2 * D / g) = (√(g / (2 * D)))⁻¹ := by rw [← sqrt_inv, inv_div]
  have hk : 0 < √(g / (2 * D)) := by positivity
  have ha : x + 1 ≠ 0 := by linarith
  have hb : x + 2 ≠ 0 := by linarith
  have ha' : 1 - θ ≠ 0 := by linarith
  have hb' : 1 - 2 * θ ≠ 0 := by linarith
  change (_ * betaMoment (1 - 2 * x) (2 * x + 4) / betaMoment (1 - x) (x + 3) ^ 2,
    _ * betaMoment (1 - 2 * x) (2 * x + 2) / betaMoment (1 - x) (x + 1) ^ 2) = _
  rw [h1 (by linarith), h3, h2, h4, hs2, ht, hinv]
  apply Prod.ext <;> dsimp only <;>
    field_simp [hs, hc, hx, ha, hb, ha', hb', hz, hk.ne', pi_pos.ne', hN.ne'] <;>
    dsimp only [x] <;> ring

/-- In the cooperative parametrization `g = rB`, `θ = −1/B`, assume `D,r,N > 0` and `B > 4`.
Let `k = √(rB/(2D))`. With constant noise multipliers `γn, γf` (physically nonnegative)
and no migration noise, the front diffusion and heterozygosity-loss rate are, respectively,

* `Df = [3γn/(16πNk)] [B²(B+4)(3B+4)/((B+2)(B+1)²)] tan(2π/B)` (S85);
* `Λ = [γf k/(4πN)] (B+4) tan(2π/B)` (S122).

The case `B = 4` is fully pushed but its perturbation integrals diverge.

Sources: Birzu, Hallatschek and Korolev (2018), SI Eqs. S16, S85, S122,
https://doi.org/10.1073/pnas.1715737115. -/
theorem cooperativeFluctuations_eq {D r N B : ℝ} (hD : 0 < D) (hr : 0 < r) (hN : 0 < N)
    (hB : 4 < B) (γn γf : ℝ) :
    cubicFluctuations D (r * B) N γn γf (-(1 / B)) =
      (3 * γn / (16 * π * N) * √(2 * D / (r * B)) *
          (B ^ 2 * (B + 4) * (3 * B + 4) / ((B + 2) * (B + 1) ^ 2)) * tan (2 * π / B),
       γf / (4 * π * N) * √(r * B / (2 * D)) * (B + 4) * tan (2 * π / B)) := by
  have hb : 0 < B := by linarith
  have hi : 0 < 1 / B := by positivity
  have hc : 1 / B < 1 / 4 := by rw [div_lt_div_iff₀ hb (by norm_num)]; linarith
  rw [cubicFluctuations_eq hD (mul_pos hr hb) hN (neg_lt_neg hc) (by linarith)
    (ne_of_lt (neg_lt_zero.mpr hi)) (by linarith),
    show 2 * π * -(1 / B) = -(2 * π / B) by ring, tan_neg]
  have ha : 0 < B + 1 := by linarith
  have ha' : 0 < B + 2 := by linarith
  have h2 : 0 < 1 - 2 * -(1 / B) := by linarith
  have h1 : 0 < 1 - -(1 / B) := by linarith
  apply Prod.ext <;> dsimp only <;>
    field_simp [hb.ne', ha.ne', ha'.ne', h1.ne', h2.ne', hN.ne', pi_pos.ne'] <;> ring

end Biology.ExpansionWave
