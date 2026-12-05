/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PellRotatedSquare
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.NumberTheory.Zsqrtd.ToReal

/-!
# Inverting the Pell interpolation and counting solutions in a rotated square

The smaller quadratic root gives the first coordinate `z` of the point on
`u² - D v² = 1` with nonnegative coordinates and `u + v = x`.
For a fundamental solution of the Pell equation, the logarithmic cutoff counts signed
powers in the rotated square `|x| + |y| ≤ λ`; if `λ < 1` the square contains no solutions.

## References

* Kun Yi Ong and Eddie Shahril Bin Ismail, *Integer Solutions of Pell Equation in a Closed
  Rotated Square Region*, INTEGERS 25 (2025), Article A112, pp. 1–14, Theorems 2.2–2.3
  (pp. 4–7) and Corollary 2.4 (p. 8). https://math.colgate.edu/~integers/z112/z112.pdf
-/

namespace MetaMathlibExt

namespace pell_inverse_closed_form

private theorem inverse_coordinates {d x : ℝ} (hd : 1 < d) (hx : 1 ≤ x) :
    let z := (d * x - Real.sqrt (d * x ^ 2 - d + 1)) / (d - 1)
    1 ≤ z ∧ Real.sqrt (z ^ 2 - 1) = Real.sqrt d * (x - z) := by
  intro z
  let r := Real.sqrt (d * x ^ 2 - d + 1)
  have hd₀ := sub_pos.mpr hd
  have hx₂ : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hxr : x ≤ r := Real.le_sqrt_of_sq_le (by
    nlinarith only [mul_nonneg hd₀.le (sub_nonneg.mpr hx₂)])
  have hr₂ : r ^ 2 = d * x ^ 2 - d + 1 := Real.sq_sqrt (by
    nlinarith only [mul_nonneg (zero_lt_one.trans hd).le (sub_nonneg.mpr hx₂)])
  have hz : z * (d - 1) = d * x - r := div_mul_cancel₀ _ hd₀.ne'
  have hz₁ : 1 ≤ z := by
    apply (le_div_iff₀ hd₀).2
    have hr : r ≤ d * (x - 1) + 1 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · nlinarith only [mul_nonneg (zero_lt_one.trans hd).le (sub_nonneg.mpr hx)]
      · nlinarith only [mul_nonneg (mul_nonneg (zero_lt_one.trans hd).le hd₀.le)
          (sq_nonneg (x - 1))]
    linarith
  have hzx : z ≤ x := by
    apply (div_le_iff₀ hd₀).2
    linarith
  -- The defining quadratic gives the norm equation for (z, x - z).
  have hnorm : z ^ 2 - 1 = d * (x - z) ^ 2 := by
    apply mul_left_cancel₀ hd₀.ne'
    linear_combination (d * x - z * (d - 1) + r) * hz - hr₂
  refine ⟨hz₁, ?_⟩
  rw [hnorm, Real.sqrt_mul (zero_lt_one.trans hd).le, Real.sqrt_sq (sub_nonneg.mpr hzx)]

end pell_inverse_closed_form

/-- **Closed form for inverting the sum of the Pell interpolating functions.** Let $D$ be an
integer, let $(\alpha, \beta)$ be the fundamental solution of the Pell equation $X^2 - D Y^2 = 1$,
put $\varepsilon = \alpha + \beta \sqrt{D}$ and $\bar\varepsilon = \alpha - \beta \sqrt{D}$, and let
$u(t) = (\varepsilon^t + \bar\varepsilon^t) / 2$ and
$v(t) = (\varepsilon^t - \bar\varepsilon^t) / (2 \sqrt{D})$ for real $t$. For every real $x \ge 1$,
put $z = (D x - \sqrt{D x^2 - D + 1}) / (D - 1)$ and
$g = \log(z + \sqrt{z^2 - 1}) / \log \varepsilon$. Then $g \ge 0$ and $u(g) + v(g) = x$.

Here $\log(z + \sqrt{z^2 - 1})$ is $\cosh^{-1}(z)$ written in logarithmic form.

Source: Kun Yi Ong and Eddie Shahril Bin Ismail, *Integer Solutions of Pell Equation in a Closed
Rotated Square Region*, INTEGERS 25 (2025), Article A112, Theorem 2.2, Equation (2.1)
(`integers-2025-A112-thm-2-2`). -/
public theorem pell_inverse_closed_form {D : ℤ} {a : Pell.Solution₁ D}
    (ha : Pell.IsFundamental a) {x : ℝ} (hx : 1 ≤ x) :
    let z : ℝ := (D * x - Real.sqrt (D * x ^ 2 - D + 1)) / (D - 1)
    let g : ℝ := Real.log (z + Real.sqrt (z ^ 2 - 1)) / Real.log (a.x + a.y * Real.sqrt D)
    0 ≤ g ∧ pellU D a.x a.y g + pellV D a.x a.y g = x := by
  intro z g
  have hD : (1 : ℝ) < D := by
    have hne : D ≠ 1 := fun h => ha.d_nonsquare (h ▸ IsSquare.one)
    have hpos := ha.d_pos
    exact_mod_cast (show (1 : ℤ) < D by omega)
  obtain ⟨hz, hrad⟩ := pell_inverse_closed_form.inverse_coordinates hD hx
  let ε : ℝ := a.x + a.y * Real.sqrt D
  have hε : 1 < ε := by
    have hα : 1 < (a.x : ℝ) := by exact_mod_cast ha.1
    have hβ : 0 ≤ (a.y : ℝ) := by exact_mod_cast ha.2.1.le
    exact lt_add_of_lt_of_nonneg hα (mul_nonneg hβ (Real.sqrt_nonneg _))
  let s := Real.sqrt (z ^ 2 - 1)
  have harg : 1 ≤ z + s := le_add_of_le_of_nonneg hz (Real.sqrt_nonneg _)
  have hpow : ε ^ g = z + s :=
    Real.rpow_logb (zero_lt_one.trans hε) hε.ne' (zero_lt_one.trans_le harg)
  have hconj : (a.x : ℝ) - a.y * Real.sqrt D = ε⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ (zero_lt_one.trans hε).ne').mp
    change (_ - _) * (_ + _) = 1
    rw [mul_comm, ← sq_sub_sq, mul_pow, Real.sq_sqrt (zero_lt_one.trans hD).le, mul_comm _ (D : ℝ)]
    exact_mod_cast a.prop
  have hinv : (z + s)⁻¹ = z - s := by
    apply (mul_eq_one_iff_inv_eq₀ (zero_lt_one.trans_le harg).ne').mp
    rw [← sq_sub_sq]
    have hs : s ^ 2 = z ^ 2 - 1 := Real.sq_sqrt (sub_nonneg.mpr (one_le_pow₀ hz))
    linarith
  refine ⟨Real.logb_nonneg hε harg, ?_⟩
  unfold pellU pellV
  change (ε ^ g + _ ^ g) / 2 + (ε ^ g - _ ^ g) / (2 * Real.sqrt D) = x
  rw [hconj, Real.inv_rpow (zero_lt_one.trans hε).le, hpow, hinv]
  rw [show s = Real.sqrt D * (x - z) from hrad]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr (zero_lt_one.trans hD))]
  ring

/-- **Floor of the inverse of the sum of the Pell interpolating functions.** Let $D$ be an
integer, let $(\alpha, \beta)$ be the fundamental solution of the Pell equation $X^2 - D Y^2 = 1$,
put $\varepsilon = \alpha + \beta \sqrt{D}$ and $\bar\varepsilon = \alpha - \beta \sqrt{D}$, and let
$u(s) = (\varepsilon^s + \bar\varepsilon^s) / 2$ and
$v(s) = (\varepsilon^s - \bar\varepsilon^s) / (2 \sqrt{D})$ for real $s$. If $x \ge 1$ and $t \ge 0$
are real numbers with $u(t) + v(t) = x$, then
$\lfloor t \rfloor = \lfloor (\log \lfloor x \rfloor + C) / \log \varepsilon \rfloor$, where
$C = \log(2 \sqrt{D} / (1 + \sqrt{D}))$.

Source: Kun Yi Ong and Eddie Shahril Bin Ismail, *Integer Solutions of Pell Equation in a Closed
Rotated Square Region*, INTEGERS 25 (2025), Article A112, Theorem 2.3, Equation (2.5)
(`integers-2025-A112-thm-2-3`). -/
public theorem pell_inverse_floor {D : ℤ} {a : Pell.Solution₁ D}
    (ha : Pell.IsFundamental a) {x t : ℝ} (hx : 1 ≤ x) (ht : 0 ≤ t)
    (htx : pellU D a.x a.y t + pellV D a.x a.y t = x) :
    ⌊t⌋ = ⌊(Real.log (⌊x⌋ : ℝ) + Real.log (2 * Real.sqrt D / (1 + Real.sqrt D))) /
      Real.log (a.x + a.y * Real.sqrt D)⌋ := by
  let r := Real.sqrt D
  have hD : (1 : ℝ) < D := by
    have hne : D ≠ 1 := fun h => ha.d_nonsquare (h ▸ IsSquare.one)
    have hpos := ha.d_pos
    exact_mod_cast (show (1 : ℤ) < D by omega)
  have hr : 1 < r := Real.lt_sqrt_of_sq_lt (by simpa using hD)
  have hr₀ : 0 < r := zero_lt_one.trans hr
  let ε : ℝ := a.x + a.y * r
  have hε : 1 < ε := by
    have hα : 1 < (a.x : ℝ) := by exact_mod_cast ha.1
    have hβ : 0 ≤ (a.y : ℝ) := by exact_mod_cast ha.2.1.le
    exact lt_add_of_lt_of_nonneg hα (mul_nonneg hβ hr₀.le)
  let e : Pell.Solution₁ D →* ℝ :=
    (Zsqrtd.toReal ha.d_pos.le).toMonoidHom.comp (Submonoid.subtype (unitary (ℤ√D)))
  have he (b : Pell.Solution₁ D) : e b = (b.x : ℝ) + b.y * r := rfl
  have hea : e a = ε := he a
  have he_inv (b : Pell.Solution₁ D) : e b⁻¹ = (b.x : ℝ) - b.y * r := by
    rw [he, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv, Int.cast_neg, neg_mul, sub_eq_add_neg]
  have hε₀ := zero_lt_one.trans hε
  have hconj : e a⁻¹ = ε⁻¹ := (mul_eq_one_iff_eq_inv₀ hε₀.ne').mp (by
    rw [← hea, ← map_mul, inv_mul_cancel, map_one])
  let A := (1 + r) / (2 * r)
  let B := 1 - A
  have hden : 0 < 2 * r := by positivity
  have hA : 0 < A := div_pos (by positivity) hden
  have hA₁ : A < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have hhalf : 1 / 2 < A := (lt_div_iff₀ hden).2 (by linarith)
  have hB : 0 < B := sub_pos.mpr hA₁
  have hBA : B < A := by dsimp only [B]; linarith
  let f (s : ℝ) := pellU D a.x a.y s + pellV D a.x a.y s
  have hF (s : ℝ) : f s = A * ε ^ s + B * (ε ^ s)⁻¹ := by
    unfold f pellU pellV
    change (ε ^ s + _ ^ s) / 2 + (ε ^ s - _ ^ s) / (2 * r) = _
    rw [← he_inv a, hconj, Real.inv_rpow hε₀.le]
    dsimp only [A, B]
    field_simp [hr₀.ne']
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    intro u hu v _ huv
    let p := ε ^ u
    let q := ε ^ v
    have hp : 1 ≤ p := Real.one_le_rpow hε.le hu
    have hpq : p < q := Real.rpow_lt_rpow_of_exponent_lt hε huv
    have hprod : 1 ≤ p * q := one_le_mul_of_one_le_of_one_le hp (hp.trans hpq.le)
    -- For 1 ≤ p < q, the inverse term drops by at most q - p.
    have hinv : p⁻¹ - q⁻¹ ≤ q - p := by
      calc
        p⁻¹ - q⁻¹ = (q - p) / (p * q) := by
          field_simp [(zero_lt_one.trans_le hp).ne', (zero_lt_one.trans_le (hp.trans hpq.le)).ne']
        _ ≤ q - p := div_le_self (sub_nonneg.mpr hpq.le) hprod
    rw [hF, hF]
    change A * p + B * p⁻¹ < A * q + B * q⁻¹
    nlinarith only [mul_le_mul_of_nonneg_left hinv hB.le,
      mul_lt_mul_of_pos_right hBA (sub_pos.mpr hpq)]
  let m (j : ℕ) : ℤ := (a ^ j).x + (a ^ j).y
  -- At natural exponents the conjugate evaluations give the two integer Pell coordinates.
  have hm (j : ℕ) : f j = (m j : ℝ) := by
    have hp : ε ^ j = ((a ^ j).x : ℝ) + (a ^ j).y * r := by
      rw [← hea, ← map_pow, he]
    have hq : ε⁻¹ ^ j = ((a ^ j).x : ℝ) - (a ^ j).y * r := by
      rw [← hconj, ← map_pow, inv_pow, he_inv]
    rw [hF, Real.rpow_natCast, ← inv_pow, hp, hq]
    simp only [m, Int.cast_add, A, B]
    field_simp [hr₀.ne']
    ring
  have htail (j : ℕ) : 0 < B * (ε ^ (j : ℝ))⁻¹ ∧ B * (ε ^ (j : ℝ))⁻¹ < 1 := by
    have hpow : 0 < ε ^ (j : ℝ) := Real.rpow_pos_of_pos hε₀ _
    refine ⟨mul_pos hB (inv_pos.mpr hpow), ?_⟩
    have hinv := (inv_le_one₀ hpow).2 (Real.one_le_rpow hε.le (Nat.cast_nonneg _))
    exact (mul_le_of_le_one_right hB.le hinv).trans_lt (by dsimp only [B]; linarith)
  -- The integer values at the two ends of the unit interval bound the rounded input.
  let n := ⌊t⌋₊
  have hn : (n : ℤ) = ⌊t⌋ := Int.natCast_floor_eq_floor ht
  have hlo : m n ≤ ⌊x⌋ := Int.le_floor.mpr (by
    rw [← hm, ← htx]
    exact hmono.monotoneOn (Nat.cast_nonneg _) ht (Nat.floor_le ht))
  have hhi : ⌊x⌋ < m (n + 1) := Int.floor_lt.mpr (by
    rw [← hm, ← htx, Nat.cast_add, Nat.cast_one]
    exact hmono ht (Set.mem_Ici.mpr (by positivity)) (Nat.lt_floor_add_one t))
  have hlo' : A * ε ^ (n : ℝ) ≤ (⌊x⌋ : ℝ) := calc
    _ ≤ f n := by rw [hF]; exact le_add_of_nonneg_right (htail n).1.le
    _ = (m n : ℝ) := hm n
    _ ≤ _ := by exact_mod_cast hlo
  have hhi' : (⌊x⌋ : ℝ) < A * ε ^ ((n : ℝ) + 1) := by
    have h : (⌊x⌋ : ℝ) + 1 ≤ (m (n + 1) : ℝ) := by
      exact_mod_cast (Int.add_one_le_iff.mpr hhi)
    rw [← hm, hF, Nat.cast_add, Nat.cast_one] at h
    have htail' := (htail (n + 1)).2
    rw [Nat.cast_add, Nat.cast_one] at htail'
    linarith only [h, htail']
  have hx₀ : 0 < (⌊x⌋ : ℝ) := by exact_mod_cast (Int.floor_pos.mpr hx)
  have hy : 0 < (⌊x⌋ : ℝ) / A := div_pos hx₀ hA
  change ⌊t⌋ = ⌊(Real.log (⌊x⌋ : ℝ) + Real.log (2 * r / (1 + r))) / Real.log ε⌋
  rw [show 2 * r / (1 + r) = A⁻¹ from (inv_div _ _).symm,
    ← Real.log_mul hx₀.ne' (inv_pos.mpr hA).ne', ← div_eq_mul_inv, Real.log_div_log, ← hn]
  symm
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨(Real.le_logb_iff_rpow_le hε hy).2 ((le_div_iff₀ hA).2 (by rwa [mul_comm])),
    (Real.logb_lt_iff_lt_rpow hε hy).2 ((div_lt_iff₀ hA).2 (by rwa [mul_comm]))⟩

-- The conjugate contribution to the sum of the two integral coordinates lies in (0, 1).
private theorem pell_pow_norm_error {D : ℤ} {a : Pell.Solution₁ D}
    (ha : Pell.IsFundamental a) (n : ℕ) :
    let r := Real.sqrt D
    let A := (1 + r) / (2 * r)
    let E : ℝ := a.x + a.y * r
    let error := ((a ^ n).x : ℝ) + (a ^ n).y - A * E ^ (n : ℝ)
    0 < error ∧ error < 1 := by
  intro r A E error
  have hD : (1 : ℝ) < D := by
    have hn := ha.d_nonsquare
    have hp := ha.d_pos
    have hne : D ≠ 1 := fun h => hn (h ▸ IsSquare.one)
    exact_mod_cast (show (1 : ℤ) < D by omega)
  have hr : 1 < r := Real.lt_sqrt_of_sq_lt (by simpa using hD)
  have hr₀ := zero_lt_one.trans hr
  have hE : 1 < E := by
    have hx : 1 < (a.x : ℝ) := by exact_mod_cast ha.1
    have hy : 0 ≤ (a.y : ℝ) := by exact_mod_cast ha.2.1.le
    exact lt_add_of_lt_of_nonneg hx (mul_nonneg hy hr₀.le)
  let e : Pell.Solution₁ D →* ℝ :=
    (Zsqrtd.toReal ha.d_pos.le).toMonoidHom.comp (Submonoid.subtype (unitary (ℤ√D)))
  have he (b : Pell.Solution₁ D) : e b = (b.x : ℝ) + b.y * r := rfl
  have hp : E ^ (n : ℝ) = ((a ^ n).x : ℝ) + (a ^ n).y * r := by
    rw [Real.rpow_natCast, ← show e a = E from he a, ← map_pow, he]
  have hpow : 0 < E ^ (n : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans hE) _
  have hq : ((a ^ n).x : ℝ) - (a ^ n).y * r = (E ^ (n : ℝ))⁻¹ := by
    apply (mul_eq_one_iff_eq_inv₀ hpow.ne').mp
    have he_inv (b : Pell.Solution₁ D) : e b⁻¹ = (b.x : ℝ) - b.y * r := by
      rw [he, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv, Int.cast_neg, neg_mul, sub_eq_add_neg]
    rw [← he_inv, hp, ← he, ← map_mul, inv_mul_cancel, map_one]
  have herror : error = (1 - A) * (E ^ (n : ℝ))⁻¹ := by
    dsimp only [error]
    rw [← hq, hp]
    dsimp only [A]
    field_simp [hr₀.ne']
    ring
  have hden : 0 < 2 * r := by positivity
  have hA₀ : 0 < A := div_pos (by positivity) hden
  have hA₁ : A < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have hinv := (inv_le_one₀ hpow).2 (Real.one_le_rpow hE.le (Nat.cast_nonneg n))
  rw [herror]
  exact ⟨mul_pos (sub_pos.mpr hA₁) (inv_pos.mpr hpow),
    (mul_le_of_le_one_right (sub_nonneg.mpr hA₁.le) hinv).trans_lt (by linarith)⟩

-- At an integral threshold the positive error below one does not change the cutoff.
private theorem pell_pow_add_le_iff {D : ℤ} {a : Pell.Solution₁ D}
    (ha : Pell.IsFundamental a) {lam : ℝ} (hlam : 1 ≤ lam) (n : ℕ) :
    (((a ^ n).x + (a ^ n).y : ℤ) : ℝ) ≤ lam ↔
      (n : ℤ) ≤ ⌊(Real.log (⌊lam⌋ : ℝ) + Real.log (2 * Real.sqrt D / (1 + Real.sqrt D))) /
        Real.log (a.x + a.y * Real.sqrt D)⌋ := by
  let r := Real.sqrt D
  let A := (1 + r) / (2 * r)
  let E : ℝ := a.x + a.y * r
  have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast ha.d_pos)
  have hA : 0 < A := div_pos (by positivity) (by positivity)
  have hE : 1 < E := by
    have hx : 1 < (a.x : ℝ) := by exact_mod_cast ha.1
    have hy : 0 ≤ (a.y : ℝ) := by exact_mod_cast ha.2.1.le
    exact lt_add_of_lt_of_nonneg hx (mul_nonneg hy hr.le)
  let s : ℤ := ⌊lam⌋
  have hs : 0 < (s : ℝ) := by
    have h : 0 < s := Int.floor_pos.mpr hlam
    exact_mod_cast h
  have hpos : 0 < (s : ℝ) / A := div_pos hs hA
  have herr :
      0 < ((a ^ n).x : ℝ) + (a ^ n).y - A * E ^ (n : ℝ) ∧
      ((a ^ n).x : ℝ) + (a ^ n).y - A * E ^ (n : ℝ) < 1 := pell_pow_norm_error ha n
  have hleft : (((a ^ n).x + (a ^ n).y : ℤ) : ℝ) ≤ lam ↔ (a ^ n).x + (a ^ n).y ≤ s :=
    Int.le_floor.symm
  change _ ↔ (n : ℤ) ≤ ⌊(Real.log (s : ℝ) + Real.log (2 * r / (1 + r))) / Real.log E⌋
  rw [hleft, Int.le_floor (z := (n : ℤ)),
    show 2 * r / (1 + r) = A⁻¹ from (inv_div _ _).symm,
    ← Real.log_mul hs.ne' (inv_pos.mpr hA).ne', ← div_eq_mul_inv, Real.log_div_log]
  push_cast
  rw [Real.le_logb_iff_rpow_le hE hpos, le_div_iff₀ hA, mul_comm _ A]
  constructor
  · intro h
    have h' : ((a ^ n).x : ℝ) + (a ^ n).y ≤ s := by exact_mod_cast h
    linarith only [h', herr.1]
  · intro h
    have h' : ((a ^ n).x : ℝ) + (a ^ n).y < (s : ℝ) + 1 := by linarith only [h, herr.2]
    have h'' : (a ^ n).x + (a ^ n).y < s + 1 := by exact_mod_cast h'
    omega

-- At zero there are two distinct signs, and at every positive exponent there are four.
private theorem ncard_pell_signed_powers {D : ℤ} {a : Pell.Solution₁ D}
    (ha : Pell.IsFundamental a) (N : ℕ) :
    ({p : ℤ × ℤ | ∃ n : ℕ, n ≤ N ∧ ∃ i j : ℤ, (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) ∧
      p = (i * (a ^ n).x, j * (a ^ n).y)} : Set (ℤ × ℤ)).ncard = 2 + 4 * N := by
  let sign (i : Bool) : ℤ := if i then 1 else -1
  have sign_mem (i : Bool) : sign i = 1 ∨ sign i = -1 := by cases i <;> simp [sign]
  have sign_surj (i : ℤ) (hi : i = 1 ∨ i = -1) : ∃ b, sign b = i := by
    rcases hi with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  have abs_sign_mul (i : Bool) (z : ℤ) : |sign i * z| = |z| := by cases i <;> simp [sign]
  have sign_inj {z : ℤ} (hz : 0 < z) : Function.Injective (fun i => sign i * z) := by
    intro i j h
    cases i <;> cases j <;> norm_num [sign] at h ⊢ <;> omega
  let T := Bool ⊕ (Fin N × Bool × Bool)
  let index : T → ℕ := Sum.elim (fun _ => 0) (fun u => u.1.val + 1)
  let g : T → ℤ × ℤ := fun u => match u with
    | .inl i => (sign i, 0)
    | .inr (n, i, j) => (sign i * (a ^ (n.val + 1)).x, sign j * (a ^ (n.val + 1)).y)
  have hy (n : ℕ) : 0 < (a ^ (n + 1)).y := Pell.Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 n
  have habs (u : T) : |(g u).2| = (a ^ index u).y := by
    cases u with
    | inl i => simp [g, index]
    | inr u => simp [g, index, abs_sign_mul, abs_of_pos (hy u.1.val)]
  have index_inj {u v : T} (h : g u = g v) : index u = index v := by
    have h' := congrArg (fun p : ℤ × ℤ => |p.2|) h
    change |(g u).2| = |(g v).2| at h'
    rw [habs, habs] at h'
    have hz : (a ^ (index u : ℤ)).y = (a ^ (index v : ℤ)).y := by simpa using h'
    exact_mod_cast (ha.y_strictMono.injective hz)
  have hg : Function.Injective g := by
    intro u v h
    have hn := index_inj h
    rcases u with i | ⟨n, i, j⟩ <;> rcases v with k | ⟨m, k, l⟩
    · have hfst : sign i = sign k := congrArg Prod.fst h
      have hi : i = k := sign_inj (z := 1) zero_lt_one (by simpa only [mul_one] using hfst)
      subst k
      rfl
    · simp [index] at hn
    · simp [index] at hn
    · have hnm : n = m := Fin.ext (Nat.succ.inj hn)
      subst m
      have hi : i = k := sign_inj (Pell.Solution₁.x_pow_pos ha.x_pos _) (congrArg Prod.fst h)
      have hj : j = l := sign_inj (hy n.val) (congrArg Prod.snd h)
      subst k l
      rfl
  have hset : Set.range g = {p | ∃ n : ℕ, n ≤ N ∧ ∃ i j : ℤ,
      (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) ∧
      p = (i * (a ^ n).x, j * (a ^ n).y)} := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      rcases u with i | ⟨n, i, j⟩
      · exact ⟨0, Nat.zero_le _, sign i, 1, sign_mem i, Or.inl rfl, by simp [g]⟩
      · exact ⟨n.val + 1, n.isLt, sign i, sign j, sign_mem i, sign_mem j, rfl⟩
    · rintro ⟨n, hn, i, j, hi, hj, hp⟩
      obtain ⟨i, rfl⟩ := sign_surj i hi
      obtain ⟨j, rfl⟩ := sign_surj j hj
      cases n with
      | zero => exact ⟨.inl i, by simpa [g] using hp.symm⟩
      | succ n => exact ⟨.inr (⟨n, hn⟩, i, j), hp.symm⟩
  rw [← hset, Set.ncard_range_of_injective hg, Nat.card_eq_fintype_card]
  simp [T]
  ring

/-- **Explicit count of Pell solutions in a closed rotated square.** Let $D$ be an integer and let
$(\alpha, \beta)$ be a fundamental solution of $x^2 - Dy^2 = 1$, that is, an integer solution
with $\alpha > 1$ and $\beta > 0$ such that $\alpha \le x$ for every integer solution $(x, y)$ with
$x > 1$ (one exists only when $D$ is positive and not a square). For $n \ge 0$ let $u_n, v_n$ be
the integers with $u_n + v_n\sqrt D = (\alpha + \beta\sqrt D)^n$. For real $\lambda$ let
$Q(\lambda)$ be the set of integer pairs $(x, y)$ with $x^2 - Dy^2 = 1$ and
$|x| + |y| \le \lambda$. If $\lambda < 1$, then $Q(\lambda)$ is empty. If $\lambda \ge 1$, let
$m = \left\lfloor \left(\log\lfloor\lambda\rfloor + \log\frac{2\sqrt D}{1 + \sqrt D}\right) /
\log(\alpha + \beta\sqrt D) \right\rfloor$; then $Q(\lambda)$ consists of the pairs
$(i\,u_n, j\,v_n)$ with $i, j \in \{1, -1\}$ and integers $0 \le n \le m$, and $Q(\lambda)$ has
exactly $2 + 4m$ elements.

Source: Kun Yi Ong and Eddie Shahril Bin Ismail, *Integer Solutions of Pell Equation in a Closed
Rotated Square Region*, INTEGERS 25 (2025), Article A112, Corollary 2.4
(`integers-2025-A112-cor-2-4`). -/
public theorem pell_solutions_in_rotated_square_explicit {D : ℤ} {a : Pell.Solution₁ D}
    (ha : Pell.IsFundamental a) (lam : ℝ) :
    let Q : Set (ℤ × ℤ) := {p | p.1 ^ 2 - D * p.2 ^ 2 = 1 ∧ ((|p.1| + |p.2| : ℤ) : ℝ) ≤ lam}
    let m : ℤ := ⌊(Real.log (⌊lam⌋ : ℝ) + Real.log (2 * Real.sqrt D / (1 + Real.sqrt D))) /
      Real.log (a.x + a.y * Real.sqrt D)⌋
    (lam < 1 → Q = ∅) ∧
    (1 ≤ lam →
      Q = {p | ∃ n : ℕ, (n : ℤ) ≤ m ∧ ∃ i j : ℤ, (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) ∧
        p = (i * (a ^ n).x, j * (a ^ n).y)} ∧
      (Q.ncard : ℤ) = 2 + 4 * m)
    := by
  intro Q m
  refine ⟨?_, fun hlam => ?_⟩
  · intro hlt
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, y⟩ ⟨hxy, hbox⟩
    have hx : x ≠ 0 := (Pell.Solution₁.mk x y hxy).x_ne_zero ha.d_pos.le
    have habs : 0 < |x| := abs_pos.mpr hx
    have hone : (1 : ℝ) ≤ ((|x| + |y| : ℤ) : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ |x| + |y| from
        (show (1 : ℤ) ≤ |x| by omega).trans (le_add_of_nonneg_right (abs_nonneg y)))
    exact (not_le_of_gt hlt) (hone.trans hbox)
  have hy (n : ℕ) : 0 ≤ (a ^ n).y := by
    cases n with
    | zero => simp
    | succ n => exact (Pell.Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 n).le
  have abs_mul_sign (i z : ℤ) (hi : i = 1 ∨ i = -1) : |i * z| = |z| := by
    rcases hi with rfl | rfl <;> simp
  have hcut (n : ℕ) (i j : ℤ) (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1) :
      ((|i * (a ^ n).x| + |j * (a ^ n).y| : ℤ) : ℝ) ≤ lam ↔ (n : ℤ) ≤ m := by
    rw [abs_mul_sign i _ hi, abs_mul_sign j _ hj,
      abs_of_pos (Pell.Solution₁.x_pow_pos ha.x_pos n), abs_of_nonneg (hy n)]
    exact pell_pow_add_le_iff ha hlam n
  have hset : Q = {p | ∃ n : ℕ, (n : ℤ) ≤ m ∧ ∃ i j : ℤ,
      (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) ∧ p = (i * (a ^ n).x, j * (a ^ n).y)} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨hxy, hbox⟩
      obtain ⟨n, i, j, hi, hj, rfl, rfl⟩ := (pell_solutions_eq_signed_powers ha x y).mp hxy
      exact ⟨n, (hcut n i j hi hj).mp hbox, i, j, hi, hj, rfl⟩
    · rintro ⟨n, hn, i, j, hi, hj, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact ⟨(pell_solutions_eq_signed_powers ha _ _).mpr ⟨n, i, j, hi, hj, rfl, rfl⟩,
        (hcut n i j hi hj).mpr hn⟩
  refine ⟨hset, ?_⟩
  have hnonneg : 0 ≤ m := by
    simpa using (pell_pow_add_le_iff ha hlam 0).mp (by simpa using hlam)
  have hm : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hnonneg
  have hn (n : ℕ) : (n : ℤ) ≤ m ↔ n ≤ m.toNat := by
    simpa only [hm] using (Int.ofNat_le (m := n) (n := m.toNat))
  rw [hset]
  simp_rw [hn]
  rw [ncard_pell_signed_powers ha]
  push_cast
  rw [hm]

end MetaMathlibExt
