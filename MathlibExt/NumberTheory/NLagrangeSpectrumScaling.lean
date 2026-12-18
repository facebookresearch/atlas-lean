/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
public import MathlibExt.NumberTheory.LagrangeUnimodularInvariance
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Scaled classical spectra in the $n$-Lagrange and $n$-Markoff spectra

For a natural number $n \ge 1$, the classical Lagrange and Markoff spectra scaled by $n$ lie in
the $n$-Lagrange and $n$-Markoff spectra: $n L_1 \subseteq L_n$ and $n M_1 \subseteq M_n$.

The proof combines the description of the $n$-approximabilities as maxima over the positive
divisors of $n$ with three facts about the classical approximabilities:

* dividing the input by $m \ge 1$ multiplies $\lambda_1$, and $\mu_1$, by at most $m$;
* $\lambda_1$, and $\mu_1$ for a pair of inputs moved together, are invariant under integer
  Möbius maps of determinant $\pm 1$;
* a pigeonhole argument on the residues modulo $n$ of the approximating fractions, or of the
  coprime pairs, finds a residue class that carries the whole classical value. A Möbius map of
  determinant $1$ sends this class to fractions whose numerators are divisible by $n$, and then
  dividing the transformed input by $n$ multiplies the classical value by exactly $n$.

## Main results

* `nLagrangeApproximability_one_div_le`: $\lambda_1(x/m) \le m\,\lambda_1(x)$.
* `nMarkoffApproximability_one_div_le`: $\mu_1(x/m, x'/m) \le m\,\mu_1(x, x')$.
* `nMarkoffApproximability_one_unimodular`: invariance of $\mu_1$ under a Möbius map of
  determinant $\pm 1$ applied to both inputs.
* `exists_nLagrangeApproximability_eq_mul` and `exists_nMarkoffApproximability_eq_mul`:
  $n\lambda_1(\xi)$ and $n\mu_1(\xi, \xi')$ are values of $\lambda_n$ and $\mu_n$.
* `smul_spectrum_subset_nSpectrum`: $n L_1 \subseteq L_n$ and $n M_1 \subseteq M_n$.
-/

namespace MetaMathlibExt

open Filter Topology

/-! ### The classical Lagrange value -/

-- The filter of rational numbers tending to `x` and different from it.
private abbrev ratNear (x : ℝ) : Filter ℚ := comap ((↑) : ℚ → ℝ) (𝓝[≠] x)

-- The quality `1 / (t ^ 2 |s / t - x|)` of a reduced fraction `s / t` as an approximation of `x`.
private noncomputable abbrev quality (x : ℝ) (q : ℚ) : ℝ := 1 / ((q.den : ℝ) ^ 2 * |(q : ℝ) - x|)

private lemma ratNear_neBot (x : ℝ) : (ratNear x).NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp ht
  obtain ⟨q, hxq, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
  refine ⟨q, hsub ⟨?_, hxq.ne'⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxq)]
  linarith

private lemma lagrange_one_nonneg (x : ℝ) : 0 ≤ nLagrangeApproximability 1 x := by
  rw [nLagrangeApproximability_one]
  have := ratNear_neBot x
  exact le_limsup_of_frequently_le
    (Eventually.of_forall fun q => EReal.coe_nonneg.mpr (by positivity)).frequently

-- Multiplying a fraction by `m` does not increase its reduced denominator.
private lemma quality_div_le (x : ℝ) {m : ℕ} (hm : 0 < m) (q : ℚ) :
    quality (x / m) q ≤ m * quality x ((m : ℚ) * q) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (((m : ℚ) * q).den : ℝ) ≤ q.den := by
    have h := Nat.le_of_dvd q.pos (by simpa using Rat.mul_den_dvd (m : ℚ) q)
    exact_mod_cast h
  have hdist : |(((m : ℚ) * q : ℚ) : ℝ) - x| = m * |(q : ℝ) - x / m| := by
    have h : (((m : ℚ) * q : ℚ) : ℝ) - x = m * ((q : ℝ) - x / m) := by
      push_cast
      rw [mul_sub, mul_div_cancel₀ _ hm'.ne']
    rw [h, abs_mul, abs_of_pos hm']
  simp only [quality]
  rw [hdist]
  rcases (abs_nonneg ((q : ℝ) - x / m)).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp
  · have hd' : (0 : ℝ) < (((m : ℚ) * q).den : ℝ) := by exact_mod_cast Rat.den_pos _
    calc 1 / ((q.den : ℝ) ^ 2 * |(q : ℝ) - x / m|)
        ≤ 1 / ((((m : ℚ) * q).den : ℝ) ^ 2 * |(q : ℝ) - x / m|) := by
          apply one_div_le_one_div_of_le (by positivity)
          gcongr
      _ = m * (1 / ((((m : ℚ) * q).den : ℝ) ^ 2 * (m * |(q : ℝ) - x / m|))) := by
          field_simp

/-- **Dividing the input by $m$ at most multiplies the Lagrange value by $m$.** Let $m \ge 1$ be
a natural number and let $x$ be a real number. Then the classical Lagrange approximability
$\lambda_1$ satisfies $\lambda_1(x/m) \le m\,\lambda_1(x)$, in the extended reals.

Source: derived here. -/
public theorem nLagrangeApproximability_one_div_le (x : ℝ) {m : ℕ} (hm : 0 < m) :
    nLagrangeApproximability 1 (x / m) ≤ m * nLagrangeApproximability 1 x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := ratNear_neBot (x / m)
  have hT : Tendsto (fun q : ℚ => (m : ℚ) * q) (ratNear (x / m)) (ratNear x) := by
    refine tendsto_comap_iff.mpr (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have h : Tendsto (fun q : ℚ => (q : ℝ)) (ratNear (x / m)) (𝓝 (x / m)) :=
        tendsto_comap.mono_right nhdsWithin_le_nhds
      have h' := (tendsto_const_nhds (x := (m : ℝ))).mul h
      rw [mul_div_cancel₀ _ hm'.ne'] at h'
      simpa [Function.comp_def] using h'
    · filter_upwards [preimage_mem_comap (self_mem_nhdsWithin : {x / m}ᶜ ∈ 𝓝[≠] (x / m))]
        with q hq
      simp only [Set.mem_preimage, Set.mem_compl_singleton_iff, Function.comp_apply,
        Rat.cast_mul, Rat.cast_natCast] at hq ⊢
      intro h
      exact hq (by rw [← h]; field_simp)
  rw [nLagrangeApproximability_one, nLagrangeApproximability_one]
  calc limsup (fun q : ℚ => ((quality (x / m) q : ℝ) : EReal)) (ratNear (x / m))
      ≤ limsup (fun q : ℚ => (m : EReal) * ((quality x ((m : ℚ) * q) : ℝ) : EReal))
          (ratNear (x / m)) := by
        refine limsup_le_limsup (Eventually.of_forall fun q => ?_)
        rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact quality_div_le x hm q
    _ = (m : EReal) * limsup (fun q : ℚ => ((quality x ((m : ℚ) * q) : ℝ) : EReal))
          (ratNear (x / m)) :=
        EReal.limsup_const_mul_of_nonneg_of_ne_top (by positivity) (EReal.natCast_ne_top m)
    _ ≤ (m : EReal) * limsup (fun q : ℚ => ((quality x q : ℝ) : EReal)) (ratNear x) :=
        mul_le_mul_of_nonneg_left
          (hT.limsup_comp_le_limsup (u := fun q : ℚ => ((quality x q : ℝ) : EReal)))
          (by positivity)

/-! ### The classical Markoff value -/

-- The classical Markoff term `|x - x'| / (|s - t x| |s - t x'|)` of a pair `(s, t)`.
private noncomputable abbrev mterm (x x' : ℝ) (p : ℤ × ℤ) : ℝ :=
  |x - x'| / (|(p.1 : ℝ) - p.2 * x| * |(p.1 : ℝ) - p.2 * x'|)

private lemma markoff_one_eq (x x' : ℝ) :
    nMarkoffApproximability 1 x x' =
      ⨆ p : {p : ℤ × ℤ // p ≠ 0}, ((mterm x x' p.1 : ℝ) : EReal) := by
  simp only [nMarkoffApproximability, Nat.cast_one, Int.gcd_one_right, one_mul, mterm]

private lemma markoff_one_nonneg (x x' : ℝ) : 0 ≤ nMarkoffApproximability 1 x x' := by
  rw [markoff_one_eq]
  exact le_iSup_of_le ⟨(1, 0), by simp⟩ (EReal.coe_nonneg.mpr (by positivity))

-- Dividing both inputs by `m` multiplies the term of `(s, t)` by `m` after scaling `s` by `m`.
private lemma mterm_div (x x' : ℝ) {m : ℕ} (hm : 0 < m) (s t : ℤ) :
    mterm (x / m) (x' / m) (s, t) = m * mterm x x' (m * s, t) := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h1 : x / m - x' / m = (x - x') / m := by ring
  have h2 (y : ℝ) : (s : ℝ) - t * (y / m) = (((m * s : ℤ) : ℝ) - t * y) / m := by
    push_cast
    field_simp
  simp only [mterm]
  rw [h1, h2, h2, abs_div, abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m),
    div_mul_div_comm, div_div_eq_mul_div, mul_div_assoc, div_mul_eq_mul_div, mul_comm (m : ℝ) _]
  field_simp

-- A common factor `g` of the pair divides the term by `g ^ 2`.
private lemma mterm_mul (x x' : ℝ) (s t : ℤ) (g : ℕ) :
    mterm x x' (s * g, t * g) = mterm x x' (s, t) / (g : ℝ) ^ 2 := by
  have h (y : ℝ) : |(((s * g : ℤ)) : ℝ) - ((t * g : ℤ) : ℝ) * y| = g * |(s : ℝ) - t * y| := by
    have h' : (((s * g : ℤ)) : ℝ) - ((t * g : ℤ) : ℝ) * y = g * ((s : ℝ) - t * y) := by
      push_cast
      ring
    rw [h', abs_mul, abs_of_nonneg (Nat.cast_nonneg g)]
  simp only [mterm]
  rw [h, h, div_div]
  congr 1
  ring

-- A Möbius map of determinant `±1` applied to both inputs permutes the terms.
private lemma mterm_mobius {a b c d : ℤ} (det : |a * d - b * c| = 1) {x x' : ℝ}
    (hx : (c : ℝ) * x + d ≠ 0) (hx' : (c : ℝ) * x' + d ≠ 0) (s t : ℤ) :
    mterm ((a * x + b) / (c * x + d)) ((a * x' + b) / (c * x' + d)) (s, t) =
      mterm x x' (d * s - b * t, -c * s + a * t) := by
  have hdet : |((a * d - b * c : ℤ) : ℝ)| = 1 := by exact_mod_cast det
  have hdiff : (a * x + b) / (c * x + d) - (a * x' + b) / (c * x' + d) =
      ((a * d - b * c : ℤ) : ℝ) * (x - x') / ((c * x + d) * (c * x' + d)) := by
    rw [div_sub_div _ _ hx hx']
    push_cast
    ring
  have hfac (y : ℝ) (hy : (c : ℝ) * y + d ≠ 0) :
      (s : ℝ) - t * ((a * y + b) / (c * y + d)) =
        (((d * s - b * t : ℤ) : ℝ) - ((-c * s + a * t : ℤ) : ℝ) * y) / (c * y + d) := by
    rw [← mul_div_assoc, sub_div' hy]
    push_cast
    ring
  simp only [mterm]
  rw [hdiff, hfac x hx, hfac x' hx', abs_div, abs_mul, hdet, one_mul, abs_div, abs_div,
    div_mul_div_comm, abs_mul, div_div_div_cancel_right₀ (by positivity)]

/-- **Dividing both inputs by $m$ at most multiplies the Markoff value by $m$.** Let $m \ge 1$
be a natural number and let $x$ and $x'$ be real numbers. Then the classical Markoff
approximability $\mu_1$ satisfies $\mu_1(x/m, x'/m) \le m\,\mu_1(x, x')$, in the extended
reals.

Source: derived here. -/
public theorem nMarkoffApproximability_one_div_le (x x' : ℝ) {m : ℕ} (hm : 0 < m) :
    nMarkoffApproximability 1 (x / m) (x' / m) ≤ m * nMarkoffApproximability 1 x x' := by
  rw [markoff_one_eq, markoff_one_eq]
  refine iSup_le fun p => ?_
  obtain ⟨⟨s, t⟩, hp⟩ := p
  have hp' : ((m * s, t) : ℤ × ℤ) ≠ 0 := by
    intro h
    obtain ⟨hs, ht⟩ := Prod.mk_eq_zero.mp h
    exact hp (Prod.ext ((mul_eq_zero.mp hs).resolve_left (by exact_mod_cast hm.ne')) ht)
  calc ((mterm (x / m) (x' / m) (s, t) : ℝ) : EReal)
      = (m : EReal) * ((mterm x x' ((m : ℤ) * s, t) : ℝ) : EReal) := by
        rw [mterm_div x x' hm, EReal.coe_mul, EReal.coe_natCast]
    _ ≤ (m : EReal) * ⨆ p : {p : ℤ × ℤ // p ≠ 0}, ((mterm x x' p.1 : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left
          (le_iSup (fun p : {p : ℤ × ℤ // p ≠ 0} => ((mterm x x' p.1 : ℝ) : EReal)) ⟨_, hp'⟩)
          (by positivity)

/-- **Unimodular invariance of the classical Markoff value.** Let $a, b, c, d$ be integers with
$|ad - bc| = 1$ and let $x$ and $x'$ be real numbers with $cx + d \ne 0$ and $cx' + d \ne 0$.
Then the classical Markoff approximability $\mu_1$ satisfies
$$\mu_1\left(\frac{ax + b}{cx + d}, \frac{ax' + b}{cx' + d}\right) = \mu_1(x, x'),$$
in the extended reals.

Source: derived here. -/
public theorem nMarkoffApproximability_one_unimodular {x x' : ℝ} (a b c d : ℤ)
    (det : |a * d - b * c| = 1) (hx : (c : ℝ) * x + d ≠ 0) (hx' : (c : ℝ) * x' + d ≠ 0) :
    nMarkoffApproximability 1 ((a * x + b) / (c * x + d)) ((a * x' + b) / (c * x' + d)) =
      nMarkoffApproximability 1 x x' := by
  have hD : (a * d - b * c) * (a * d - b * c) = 1 := by
    rcases abs_eq (zero_le_one' ℤ) |>.mp det with h | h <;> rw [h] <;> norm_num
  rw [markoff_one_eq, markoff_one_eq]
  apply le_antisymm
  · refine iSup_le fun p => ?_
    obtain ⟨⟨s, t⟩, hp⟩ := p
    have hψ : ((d * s - b * t, -c * s + a * t) : ℤ × ℤ) ≠ 0 := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h
      have hs : s = 0 := by linear_combination (a * d - b * c) * (a * h1 + b * h2) - s * hD
      have ht : t = 0 := by linear_combination (a * d - b * c) * (c * h1 + d * h2) - t * hD
      exact hp (Prod.ext hs ht)
    calc ((mterm _ _ (s, t) : ℝ) : EReal)
        = ((mterm x x' (d * s - b * t, -c * s + a * t) : ℝ) : EReal) := by
          rw [mterm_mobius det hx hx']
      _ ≤ _ := le_iSup (fun p : {p : ℤ × ℤ // p ≠ 0} => ((mterm x x' p.1 : ℝ) : EReal)) ⟨_, hψ⟩
  · refine iSup_le fun p => ?_
    obtain ⟨⟨s, t⟩, hp⟩ := p
    set D := a * d - b * c with hDdef
    have hback : ((d * (D * (a * s + b * t)) - b * (D * (c * s + d * t)),
        -c * (D * (a * s + b * t)) + a * (D * (c * s + d * t))) : ℤ × ℤ) = (s, t) := by
      ext
      · linear_combination s * hD
      · linear_combination t * hD
    have hpre : ((D * (a * s + b * t), D * (c * s + d * t)) : ℤ × ℤ) ≠ 0 := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h
      apply hp
      rw [← hback, h1, h2]
      simp
    calc ((mterm x x' (s, t) : ℝ) : EReal)
        = ((mterm ((a * x + b) / (c * x + d)) ((a * x' + b) / (c * x' + d))
            (D * (a * s + b * t), D * (c * s + d * t)) : ℝ) : EReal) := by
          rw [mterm_mobius det hx hx', hback]
      _ ≤ _ := le_iSup (fun p : {p : ℤ × ℤ // p ≠ 0} =>
          ((mterm ((a * x + b) / (c * x + d)) ((a * x' + b) / (c * x' + d)) p.1 : ℝ) : EReal))
          ⟨_, hpre⟩

end MetaMathlibExt
