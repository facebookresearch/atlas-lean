/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Algebra.QuadraticPositiveRoots
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Imaginary roots of quadratic delay characteristic equations

The norm equation determines the frequency; the argument determines the delay modulo a period.
At a simple frequency the real part of the derivative of the inverse root branch has the sign
of the slope of the frequency polynomial. Inverting that branch preserves this sign.
-/

@[expose] public section

open Complex Filter
open scoped Topology

/-- Four real coefficients of the delay characteristic function
`z² + a z + b + (c z + d) exp(-z τ)`.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equation (10). -/
structure QuadraticDelay where
  /-- Linear coefficient of the undelayed polynomial.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equation (10). -/
  a : ℝ
  /-- Constant coefficient of the undelayed polynomial.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equation (10). -/
  b : ℝ
  /-- Linear coefficient of the delayed polynomial.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equation (10). -/
  c : ℝ
  /-- Constant coefficient of the delayed polynomial.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equation (10). -/
  d : ℝ

namespace QuadraticDelay

/-- For real delay `τ` and complex `z`, the characteristic function is
`z² + a z + b + (c z + d) exp(-z τ)`.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equation (10). -/
noncomputable def characteristic (q : QuadraticDelay) (τ : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 + q.a * z + q.b + (q.c * z + q.d) * exp (-(z * τ))

/-- The real polynomial in squared frequency is
`h(u) = u² + (a² - 2b - c²) u + b² - d²`.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equations (16)–(17). -/
noncomputable def frequencyPoly (q : QuadraticDelay) (u : ℝ) : ℝ :=
  u ^ 2 + (q.a ^ 2 - 2 * q.b - q.c ^ 2) * u + (q.b ^ 2 - q.d ^ 2)

private noncomputable def P (q : QuadraticDelay) (z : ℂ) : ℂ := z ^ 2 + q.a * z + q.b
private noncomputable def Q (q : QuadraticDelay) (z : ℂ) : ℂ := q.c * z + q.d

private theorem norm_identity (q : QuadraticDelay) (ω : ℝ) :
    normSq (q.P (ω * I)) - normSq (q.Q (ω * I)) = q.frequencyPoly (ω ^ 2) := by
  simp [P, Q, normSq_apply, sq, mul_re, mul_im, frequencyPoly]
  ring

private theorem phaseForm (q : QuadraticDelay) (τ : ℝ) (z : ℂ) :
    q.characteristic τ z = 0 ↔ q.P z * exp (z * τ) = -q.Q z := by
  change q.P z + q.Q z * exp (-(z * τ)) = 0 ↔ _
  rw [exp_neg, ← div_eq_mul_inv, add_eq_zero_iff_eq_neg, ← neg_div,
    eq_div_iff (exp_ne_zero _)]

/-- With nonzero delayed polynomial `c iω + d`, the signed base phase is the principal
argument of `-(c iω + d)/((iω)² + a iω + b)` at a crossing frequency. Equivalently it is
`atan2(ω(cω² + ad - bc), (d - ac)ω² - bd)`. The latter formula defines it for all real
`ω`, with argument zero at the origin. Its range is `(-π, π]`.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.3, equation (21), quadrant fixed by (14)–(15). -/
noncomputable def phase (q : QuadraticDelay) (ω : ℝ) : ℝ :=
  (⟨(q.d - q.a * q.c) * ω ^ 2 - q.b * q.d,
    ω * (q.c * ω ^ 2 + q.a * q.d - q.b * q.c)⟩ : ℂ).arg

private theorem phase_eq (q : QuadraticDelay) (ω : ℝ) (hp : q.P (ω * I) ≠ 0) :
    q.phase ω = (-q.Q (ω * I) / q.P (ω * I)).arg := by
  rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc,
    Complex.arg_mul_real (inv_pos.mpr (normSq_pos.mpr hp))]
  unfold phase
  congr 1
  apply Complex.ext <;> simp [P, Q, pow_two, mul_re, mul_im] <;> ring

private theorem exp_real_iff (x θ : ℝ) :
    exp (x * I) = exp (θ * I) ↔ ∃ k : ℤ, x = θ + k * (2 * Real.pi) := by
  rw [exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [mul_im, mul_re] using congrArg Complex.im hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- Let `ω > 0`, `τ ≥ 0` and `c iω + d ≠ 0`. Then `iω` is a root exactly when `h(ω²) = 0`
and `τ = (phase(ω) + 2πk)/ω` for a natural number `k`. With the signed principal phase the
`k = 0` term can be negative; the nonnegative-delay hypothesis discards it.

Sources: J. A. Collera, arXiv:2009.12666v2, §§2.2–2.3, equations (13)–(17), (21). -/
theorem imaginaryRoot_iff (q : QuadraticDelay) {ω τ : ℝ} (hω : 0 < ω) (hτ : 0 ≤ τ)
    (hq : (q.c : ℂ) * (ω * I) + q.d ≠ 0) :
    q.characteristic τ (ω * I) = 0 ↔ q.frequencyPoly (ω ^ 2) = 0 ∧
      ∃ k : ℕ, τ = (q.phase ω + k * (2 * Real.pi)) / ω := by
  let z : ℂ := ω * I
  change q.Q z ≠ 0 at hq
  have he : z * τ = ((ω * τ : ℝ) : ℂ) * I := by dsimp [z]; push_cast; ring
  have hnexp : ‖exp (z * τ)‖ = 1 := by rw [he, norm_exp]; simp
  have hnorm : q.frequencyPoly (ω ^ 2) = 0 ↔ ‖q.P z‖ = ‖q.Q z‖ := by
    rw [← q.norm_identity, sub_eq_zero, normSq_eq_norm_sq, normSq_eq_norm_sq]
    exact ⟨fun h => by nlinarith [norm_nonneg (q.P z), norm_nonneg (q.Q z)], fun h => by rw [h]⟩
  rw [phaseForm]
  change q.P z * exp (z * τ) = -q.Q z ↔ _
  constructor
  · intro h
    have hn : ‖q.P z‖ = ‖q.Q z‖ := by simpa [norm_mul, hnexp] using congrArg norm h
    have hp : q.P z ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hq)
    have hex : exp (z * τ) = -q.Q z / q.P z := (eq_div_iff hp).2 (by rwa [mul_comm])
    have hu : ‖-q.Q z / q.P z‖ = 1 := by rw [← hex, hnexp]
    have hangle := norm_mul_exp_arg_mul_I (-q.Q z / q.P z)
    rw [hu, ofReal_one, one_mul, ← q.phase_eq ω hp, ← hex, he] at hangle
    obtain ⟨k, hk⟩ := (exp_real_iff ..).mp hangle.symm
    have hk0 : 0 ≤ k := by
      by_contra! hneg
      have hle : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      have hb : q.phase ω ≤ Real.pi := Complex.arg_le_pi _
      nlinarith [mul_nonneg hω.le hτ, mul_nonneg (show 0 ≤ -(k : ℝ) - 1 by linarith) Real.pi_pos.le,
        Real.pi_pos]
    refine ⟨hnorm.mpr hn, k.toNat, (eq_div_iff hω.ne').2 ?_⟩
    rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hk0, mul_comm τ]
    exact hk
  · rintro ⟨hf, k, hk⟩
    have hn := hnorm.mp hf
    have hp : q.P z ≠ 0 := norm_ne_zero_iff.mp (hn ▸ norm_ne_zero_iff.mpr hq)
    have hu : ‖-q.Q z / q.P z‖ = 1 := by
      rw [norm_div, norm_neg, hn, div_self (norm_ne_zero_iff.mpr hq)]
    have hangle := norm_mul_exp_arg_mul_I (-q.Q z / q.P z)
    rw [hu, ofReal_one, one_mul, ← q.phase_eq ω hp] at hangle
    have hx := (exp_real_iff (ω * τ) (q.phase ω)).mpr ⟨k, by
      rw [Int.cast_natCast]; linarith [(eq_div_iff hω.ne').mp hk]⟩
    rw [he, hx, hangle, mul_comm, div_mul_cancel₀ _ hp]

/-- At positive frequency `ω` with `c iω + d ≠ 0`, a nonnegative critical delay exists if
and only if `h(ω²) = 0`.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equations (13)–(17), and §2.3. -/
theorem exists_imaginaryRoot_iff (q : QuadraticDelay) {ω : ℝ} (hω : 0 < ω)
    (hq : (q.c : ℂ) * (ω * I) + q.d ≠ 0) :
    (∃ τ ≥ 0, q.characteristic τ (ω * I) = 0) ↔ q.frequencyPoly (ω ^ 2) = 0 := by
  constructor
  · rintro ⟨τ, hτ, hr⟩
    exact ((q.imaginaryRoot_iff hω hτ hq).mp hr).1
  · intro hf
    let τ := (q.phase ω + 1 * (2 * Real.pi)) / ω
    have hb : -Real.pi < q.phase ω := Complex.neg_pi_lt_arg _
    have ht : 0 ≤ τ := div_nonneg (by linarith [Real.pi_pos]) hω.le
    exact ⟨τ, ht, (q.imaginaryRoot_iff hω ht hq).mpr ⟨hf, 1, by simp [τ]⟩⟩

private theorem crossingSquares_eq (q : QuadraticDelay) (hc : q.c ≠ 0) :
    {u : ℝ | 0 < u ∧ ∃ τ ≥ 0, q.characteristic τ (√u * I) = 0} =
      {u : ℝ | 0 < u ∧ q.frequencyPoly u = 0} := by
  ext u
  simp only [Set.mem_ofPred_eq]
  apply and_congr_right
  intro hu
  have hw := Real.sqrt_pos.mpr hu
  have hQ : (q.c : ℂ) * (√u * I) + q.d ≠ 0 := by
    intro h
    exact (mul_ne_zero hc hw.ne') (by simpa [mul_im, mul_re] using congrArg Complex.im h)
  rw [q.exists_imaginaryRoot_iff hw hQ, Real.sq_sqrt hu.le]

/-- If `c ≠ 0`, the set of positive squared frequencies `u` such that `i√u` is a
characteristic root at some nonnegative delay is finite.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, equations (16)–(17) and Lemma 1. -/
theorem finite_crossingSquares (q : QuadraticDelay) (hc : q.c ≠ 0) :
    {u : ℝ | 0 < u ∧ ∃ τ ≥ 0, q.characteristic τ (√u * I) = 0}.Finite := by
  rw [q.crossingSquares_eq hc]
  simpa [frequencyPoly] using Real.finite_setOf_pos_quadratic_eq_zero (a := 1) one_ne_zero
    (q.a ^ 2 - 2 * q.b - q.c ^ 2) (q.b ^ 2 - q.d ^ 2)

/-- If `c ≠ 0`, the number of distinct positive squared frequencies admitting an imaginary
root at some nonnegative delay is determined by `α = a² - 2b - c²` and `β = b² - d²`.
It is one for `β < 0`; for `β = 0` it is one exactly if `α < 0` and zero otherwise.
For `β > 0` and `α < 0` it is two, one or zero according as `α² - 4β` is positive,
zero or negative; for `β > 0` and `α ≥ 0` it is zero.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, Lemma 1. -/
theorem ncard_crossingSquares (q : QuadraticDelay) (hc : q.c ≠ 0) :
    let α := q.a ^ 2 - 2 * q.b - q.c ^ 2
    let β := q.b ^ 2 - q.d ^ 2
    {u : ℝ | 0 < u ∧ ∃ τ ≥ 0, q.characteristic τ (√u * I) = 0}.ncard =
      if β < 0 then 1 else if β = 0 then (if α < 0 then 1 else 0)
      else if α < 0 ∧ 0 < α ^ 2 - 4 * β then 2
      else if α < 0 ∧ α ^ 2 - 4 * β = 0 then 1 else 0 := by
  intro α β
  rw [q.crossingSquares_eq hc]
  simpa [discrim, frequencyPoly, α, β] using
    Real.ncard_setOf_pos_quadratic_eq_zero (a := 1) zero_lt_one α β

/-- Real coefficients give conjugate roots: for all `τ,z`, evaluation at `conj z` is the
conjugate of evaluation at `z`.

Sources: J. A. Collera, arXiv:2009.12666v2, §2.2, before equation (13). -/
theorem characteristic_conj (q : QuadraticDelay) (τ : ℝ) (z : ℂ) :
    q.characteristic τ (star z) = star (q.characteristic τ z) := by
  simp [characteristic, ← Complex.exp_conj]

private theorem inverseDelayDerivative (q : QuadraticDelay) {τ ω : ℝ} (hω : 0 < ω)
    (hr : q.characteristic τ (ω * I) = 0) (hq : q.Q (ω * I) ≠ 0) :
    let z : ℂ := ω * I
    let v := ((q.c : ℂ) / q.Q z - (2 * z + q.a) / q.P z - τ) / z
    v.re * normSq (q.Q z) = 2 * ω ^ 2 + (q.a ^ 2 - 2 * q.b - q.c ^ 2) := by
  intro z v
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hω.ne') I_ne_zero
  have he : ‖exp (z * τ)‖ = 1 := by rw [norm_exp]; simp [z, mul_re, mul_im]
  have hn : ‖q.P z‖ = ‖q.Q z‖ := by
    simpa [norm_mul, he] using congrArg norm ((q.phaseForm τ z).mp hr)
  have hs : normSq (q.P z) = normSq (q.Q z) := by simp [normSq_eq_norm_sq, hn]
  have hmul : v * z = (q.c : ℂ) / q.Q z - (2 * z + q.a) / q.P z - τ := div_mul_cancel₀ _ hz
  have him := congrArg Complex.im hmul
  simp only [div_im, sub_im, hs] at him
  have hm : normSq (q.Q z) ≠ 0 := (normSq_pos.mpr hq).ne'
  field_simp [hm] at him
  have hid : v.re * ω * normSq (q.Q z) = -(q.c * (q.c * ω)) -
      (ω * 2 * (-(ω * ω) + q.b) - q.a * (q.a * ω)) := by
    simpa [P, Q, z, pow_two, mul_re, mul_im] using him
  apply mul_left_cancel₀ hω.ne' (b := v.re * normSq (q.Q z))
  linear_combination hid

/-- For real delay `τ` and positive frequency `ω`, suppose `iω` is a root, `c iω + d ≠ 0`,
and `s = 2ω² + a² - 2b - c² ≠ 0`. There is a branch `g` with `g(τ) = iω` that satisfies
the characteristic equation near `τ` and is differentiable at `τ`. The derivative of its real
part at `τ` has the sign of `s = h'(ω²)` (their product is positive).

Sources: J. A. Collera, arXiv:2009.12666v2, §2.4. The local branch is constructed here. -/
theorem exists_crossingBranch (q : QuadraticDelay) {τ ω : ℝ} (hω : 0 < ω)
    (hr : q.characteristic τ (ω * I) = 0) (hq : (q.c : ℂ) * (ω * I) + q.d ≠ 0)
    (hs : 2 * ω ^ 2 + (q.a ^ 2 - 2 * q.b - q.c ^ 2) ≠ 0) :
    ∃ (g : ℝ → ℂ) (v : ℝ), g τ = ω * I ∧ (∀ᶠ t in 𝓝 τ, q.characteristic t (g t) = 0) ∧
      DifferentiableAt ℝ g τ ∧ HasDerivAt (fun t => (g t).re) v τ ∧
      0 < v * (2 * ω ^ 2 + (q.a ^ 2 - 2 * q.b - q.c ^ 2)) := by
  let z : ℂ := ω * I
  change q.Q z ≠ 0 at hq
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hω.ne') I_ne_zero
  have hphase := (q.phaseForm τ z).mp hr
  have hp : q.P z ≠ 0 := by intro h; simp [h, hq] at hphase
  let R (w : ℂ) := (q.Q w / q.Q z) / (q.P w / q.P z)
  let L (w : ℂ) := (Complex.log (R w) + z * τ) / w
  let s := (q.c : ℂ) / q.Q z - (2 * z + q.a) / q.P z
  let v := (s - τ) / z
  have hR : R z = 1 := by simp [R, hq, hp]
  have hL : L z = τ := by simp [L, hR, hz, mul_div_cancel_left₀]
  have hP : HasStrictDerivAt q.P (2 * z + q.a) z := by
    unfold P
    simpa using (((hasStrictDerivAt_id z).fun_pow 2).add
      ((hasStrictDerivAt_id z).const_mul (q.a : ℂ))).add_const (q.b : ℂ)
  have hQ : HasStrictDerivAt q.Q (q.c : ℂ) z := by
    unfold Q
    simpa using (((hasStrictDerivAt_id z).const_mul (q.c : ℂ)).add_const (q.d : ℂ))
  have hdR : HasStrictDerivAt R s z := by
    refine ((hQ.div_const (q.Q z)).div (hP.div_const (q.P z)) (div_ne_zero hp hp)).congr_deriv ?_
    simp [s, hq, hp]
  have hslit : R z ∈ slitPlane := by simp [hR, mem_slitPlane_iff]
  have hd : HasStrictDerivAt L v z := by
    refine (((hdR.clog hslit).add_const (z * τ)).div (hasStrictDerivAt_id z) hz).congr_deriv ?_
    simp [hR, v]; field_simp
  have hre : v.re * normSq (q.Q z) = _ := q.inverseDelayDerivative hω hr hq
  have hvre : v.re ≠ 0 := fun h => hs (by rw [← hre, h, zero_mul])
  have hv : v ≠ 0 := fun h => hvre (h ▸ rfl)
  let G := hd.localInverse L v z hv
  have hG : G (τ : ℂ) = z := hL ▸ (hd.eventually_left_inverse hv).self_of_nhds
  have hdG := hd.to_localInverse hv
  rw [hL] at hdG
  have hdg : HasDerivAt (fun t : ℝ => G (t : ℂ)) v⁻¹ τ := hdG.hasDerivAt.comp_ofReal
  refine ⟨fun t => G (t : ℂ), v⁻¹.re, hG, ?_, hdg.differentiableAt,
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hdg, ?_⟩
  · have hi := hd.eventually_right_inverse hv
    rw [hL] at hi
    have hc := hdg.continuousAt
    have hgood : ∀ᶠ w in 𝓝 z, w ≠ 0 ∧ q.P w ≠ 0 ∧ q.Q w ≠ 0 := by
      have hpc : Continuous q.P := by unfold P; fun_prop
      have hqc : Continuous q.Q := by unfold Q; fun_prop
      exact (eventually_ne_nhds hz).and ((hpc.continuousAt.eventually_ne hp).and
        (hqc.continuousAt.eventually_ne hq))
    have hnear : Tendsto (fun t : ℝ => G (t : ℂ)) (𝓝 τ) (𝓝 z) := hG ▸ hc.tendsto
    filter_upwards [((Complex.continuous_ofReal.tendsto τ).eventually hi), hnear.eventually hgood]
      with t ht hw
    let w := G (t : ℂ)
    obtain ⟨hw0, hwp, hwq⟩ := hw
    have hvL : (Complex.log (R w) + z * τ) / w = t := ht
    have heq : w * t = Complex.log (R w) + z * τ := by
      rw [div_eq_iff hw0] at hvL; linear_combination -hvL
    change q.P w ≠ 0 at hwp
    have hR0 : R w ≠ 0 := div_ne_zero (div_ne_zero hwq hq) (div_ne_zero hwp hp)
    apply (q.phaseForm t w).mpr
    rw [heq, exp_add, exp_log hR0]
    dsimp only [R]
    field_simp [hp, hq, hwp]
    linear_combination q.Q w * hphase
  · rw [Complex.inv_re, ← hre]
    calc 0 < v.re ^ 2 * normSq (q.Q z) / normSq v :=
          div_pos (mul_pos (sq_pos_of_ne_zero hvre) (normSq_pos.mpr hq)) (normSq_pos.mpr hv)
      _ = _ := by ring

end QuadraticDelay
