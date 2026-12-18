/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
import MathlibExt.NumberTheory.LagrangeUnimodularInvariance
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Scaled classical spectra in the $n$-Lagrange and $n$-Markoff spectra

For a natural number $n \ge 1$, the classical Lagrange and Markoff spectra scaled by $n$ lie in
the $n$-Lagrange and $n$-Markoff spectra: $n L_1 \subseteq L_n$ and $n M_1 \subseteq M_n$.

The proof combines the description of the $n$-approximabilities as maxima over the positive
divisors of $n$ with three facts about the classical approximabilities $\lambda_1$ and $\mu_1$:

* for a natural number $m \ge 1$ and real inputs, $\lambda_1(x/m) \le m\,\lambda_1(x)$ and
  $\mu_1(x/m, x'/m) \le m\,\mu_1(x, x')$;
* for integers $a, b, c, d$ with $|ad - bc| = 1$, the map $x \mapsto (ax + b)/(cx + d)$
  preserves $\lambda_1$ at irrational inputs, and preserves $\mu_1$ when applied to both inputs
  of a pair at which $cx + d$ does not vanish;
* for irrational inputs, a pigeonhole argument on the residues modulo $n$ of the reduced
  approximating fractions, or of the coprime pairs of integers, finds a residue class that
  carries the whole classical value. A map as above with $ad - bc = 1$ sends this class to
  fractions, or pairs, whose numerators are divisible by $n$, so that dividing the transformed
  input by $n$ multiplies the classical value by at least $n$, hence by exactly $n$.

## Main results

* `nLagrangeApproximability_one_div_le`: $\lambda_1(x/m) \le m\,\lambda_1(x)$ for $m \ge 1$.
* `nMarkoffApproximability_one_div_le`: $\mu_1(x/m, x'/m) \le m\,\mu_1(x, x')$ for $m \ge 1$.
* `nMarkoffApproximability_one_unimodular`: invariance of $\mu_1$ under a Möbius map of
  determinant $\pm 1$ applied to both inputs, where its denominator does not vanish.
* `exists_nLagrangeApproximability_eq_mul` and `exists_nMarkoffApproximability_eq_mul`: for
  $n \ge 1$, an irrational $\xi$ and an irrational $\xi' \ne \xi$, the values $n\lambda_1(\xi)$
  and $n\mu_1(\xi, \xi')$ are values of $\lambda_n$ and $\mu_n$ at irrational inputs.
* `smul_spectrum_subset_nSpectrum`: $n L_1 \subseteq L_n$ and $n M_1 \subseteq M_n$ for
  $n \ge 1$.

## References

* [B. Dong, S. Dupont, E. M. O'Dorney and W. T. Waitkus, *Raney Transducers and the Lowest Point of
  the n-Lagrange Spectrum* (§1, p. 2, and Proposition 13 with its proof, p. 9)][dong2025raney].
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
$|ad - bc| = 1$, let $x$ and $x'$ be real numbers with $cx + d \ne 0$ and $cx' + d \ne 0$, and
let $\mu_1$ be the classical Markoff approximability. Then
$\mu_1((ax + b)/(cx + d), (ax' + b)/(cx' + d)) = \mu_1(x, x')$, in the extended reals.

Source: [B. Dong, S. Dupont, E. M. O'Dorney and W. T. Waitkus, *Raney Transducers and the Lowest
Point of the n-Lagrange Spectrum* (§1, p. 2)][dong2025raney], recalled there as a classical fact
for distinct irrational $x$ and $x'$; the statement for all real $x$ and $x'$ with
$cx + d \ne 0$ and $cx' + d \ne 0$ is derived here. -/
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

/-! ### Pigeonhole on residue classes and Möbius maps -/

-- Some fibre of a map to a finite type carries the whole limsup.
private lemma exists_limsup_fiber_eq {α κ β : Type*} [CompleteLinearOrder β] [Finite κ]
    [Nonempty κ] (f : Filter α) (u : α → β) (cls : α → κ) :
    ∃ r, limsup u (f ⊓ 𝓟 {a | cls a = r}) = limsup u f := by
  obtain ⟨r, hr⟩ := exists_eq_ciSup_of_finite (f := fun r => limsup u (f ⊓ 𝓟 {a | cls a = r}))
  refine ⟨r, le_antisymm (limsup_le_limsup_of_le inf_le_left) ?_⟩
  rw [hr]
  refine (limsup_le_iff).mpr fun y hy => ?_
  have h (r' : κ) : ∀ᶠ a in f, a ∈ {a | cls a = r'} → u a < y :=
    eventually_inf_principal.mp (eventually_lt_of_limsup_lt
      ((le_iSup (fun r => limsup u (f ⊓ 𝓟 {a | cls a = r})) r').trans_lt hy))
  filter_upwards [eventually_all.mpr h] with a ha using ha (cls a) rfl

-- Some fibre of a map to a finite type carries the whole supremum.
private lemma exists_iSup_fiber_eq {ι κ β : Type*} [CompleteLinearOrder β] [Finite κ]
    [Nonempty κ] (u : ι → β) (cls : ι → κ) :
    ∃ r, ⨆ (i) (_ : cls i = r), u i = ⨆ i, u i := by
  obtain ⟨r, hr⟩ := exists_eq_ciSup_of_finite (f := fun r => ⨆ (i) (_ : cls i = r), u i)
  exact ⟨r, hr.trans (le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup u i)
    (iSup_le fun i => le_iSup_of_le (cls i) (le_iSup₂_of_le i rfl le_rfl)))⟩

-- The denominator of an integer Möbius map of nonzero determinant vanishes at no irrational.
private lemma mobius_den_ne {x : ℝ} (hx : Irrational x) {a b c d : ℤ}
    (hdet : a * d - b * c ≠ 0) : (c : ℝ) * x + d ≠ 0 := by
  intro h
  by_cases hc : c = 0
  · subst hc
    have hd : d = 0 := by exact_mod_cast (show (d : ℝ) = 0 by simpa using h)
    exact hdet (by simp [hd])
  · have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
    exact hx ⟨(-d : ℚ) / c, by push_cast; rw [div_eq_iff hc']; linear_combination -h⟩

-- An integer Möbius map of nonzero determinant sends irrationals to irrationals.
private lemma irrational_mobius {x : ℝ} (hx : Irrational x) {a b c d : ℤ}
    (hdet : a * d - b * c ≠ 0) : Irrational ((a * x + b) / (c * x + d)) := by
  have hden := mobius_den_ne hx hdet
  rintro ⟨r, hr⟩
  have h1 : (r : ℝ) * (c * x + d) = a * x + b := by rw [hr, div_mul_cancel₀ _ hden]
  by_cases hrc : (r : ℝ) * c - a = 0
  · apply hdet
    have h2 : ((a * d - b * c : ℤ) : ℝ) = 0 := by
      push_cast
      linear_combination (c : ℝ) * h1 - (d + c * x) * hrc
    exact_mod_cast h2
  · apply hx
    refine ⟨(b - r * d) / (r * c - a), ?_⟩
    push_cast
    rw [div_eq_iff hrc]
    linear_combination (-1 : ℝ) * h1

/-! ### Residue classes modulo `n` -/

-- The Lagrange step: a residue class of fractions modulo `n` carrying the Lagrange value of `ξ`
-- is moved by a Möbius map of determinant `1` to fractions with numerators divisible by `n`.
private lemma exists_lagrange_mul_le {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ} (hn : 0 < n) :
    ∃ η : ℝ, Irrational η ∧ nLagrangeApproximability 1 η = nLagrangeApproximability 1 ξ ∧
      (n : EReal) * nLagrangeApproximability 1 ξ ≤ nLagrangeApproximability 1 (η / n) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let cls : ℚ → ZMod n × ZMod n := fun q => ((q.num : ZMod n), ((q.den : ℤ) : ZMod n))
  obtain ⟨r, hr⟩ := exists_limsup_fiber_eq (ratNear ξ) (fun q => ((quality ξ q : ℝ) : EReal)) cls
  set G := ratNear ξ ⊓ 𝓟 {q | cls q = r} with hGdef
  have hGL : limsup (fun q => ((quality ξ q : ℝ) : EReal)) G = nLagrangeApproximability 1 ξ :=
    hr.trans (nLagrangeApproximability_one ξ).symm
  have hG : G.NeBot := by
    refine ⟨fun hbot => ?_⟩
    have h0 := lagrange_one_nonneg ξ
    rw [← hGL, hbot, limsup_bot] at h0
    exact absurd h0 (by simp)
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℚ, cls q₀ = r := by
    by_contra h
    apply hG.ne
    rw [hGdef, Set.eq_empty_of_forall_notMem (s := {q | cls q = r}) fun q hq => h ⟨q, hq⟩,
      principal_empty, inf_bot_eq]
  -- A Möbius map of determinant `1` sending `q₀` to `0`.
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℤ, s₀ = q₀.num := ⟨_, rfl⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℤ, t₀ = q₀.den := ⟨_, rfl⟩
  have hcop : Int.gcd s₀ t₀ = 1 := by
    rw [hs₀, ht₀]
    exact q₀.reduced
  obtain ⟨c, d, hbez⟩ : ∃ c d : ℤ, s₀ * c + t₀ * d = 1 :=
    ⟨Int.gcdA s₀ t₀, Int.gcdB s₀ t₀, by
      have h := Int.gcd_eq_gcd_ab s₀ t₀
      rw [hcop] at h
      exact_mod_cast h.symm⟩
  have hbez' : (s₀ : ℝ) * c + t₀ * d = 1 := by exact_mod_cast hbez
  have hdet : t₀ * d - -s₀ * c = 1 := by linear_combination hbez
  have hdet0 : t₀ * d - -s₀ * c ≠ 0 := by rw [hdet]; exact one_ne_zero
  have hden : (c : ℝ) * ξ + d ≠ 0 := mobius_den_ne hξ hdet0
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ((t₀ : ℝ) * ξ + ((-s₀ : ℤ) : ℝ)) / (c * ξ + d) := ⟨_, rfl⟩
  have hη : Irrational η := hηdef ▸ irrational_mobius hξ hdet0
  refine ⟨η, hη, hηdef ▸ lagrange_value_unimodular hξ t₀ (-s₀) c d (by rw [hdet, abs_one]), ?_⟩
  -- On the class, `n` divides `t₀ s - s₀ t` for the reduced fraction `s / t`.
  have hdvd {q : ℚ} (hq : cls q = r) : (n : ℤ) ∣ t₀ * q.num - s₀ * q.den := by
    have hq' : cls q = cls q₀ := hq.trans hq₀.symm
    have h1 : (q.num : ZMod n) = (s₀ : ZMod n) := by rw [hs₀]; exact congrArg Prod.fst hq'
    have h2 : ((q.den : ℤ) : ZMod n) = (t₀ : ZMod n) := by rw [ht₀]; exact congrArg Prod.snd hq'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul, h1, h2]
    ring
  let φ : ℚ → ℚ := fun q => Rat.divInt ((t₀ * q.num - s₀ * q.den) / n) (c * q.num + d * q.den)
  have hnum (q : ℚ) : (q.num : ℝ) = q * q.den := by exact_mod_cast q.mul_den_eq_num.symm
  have hden0 (q : ℚ) : (q.den : ℝ) ≠ 0 := by positivity
  have hB (q : ℚ) : ((c * q.num + d * q.den : ℤ) : ℝ) = q.den * (c * q + d) := by
    push_cast
    rw [hnum]
    ring
  have hφval {q : ℚ} (hq : cls q = r) :
      ((φ q : ℚ) : ℝ) = ((t₀ : ℝ) * q - s₀) / (n * (c * q + d)) := by
    simp only [φ, Rat.cast_divInt]
    rw [Int.cast_div (hdvd hq) (by exact_mod_cast hn.ne'), hB]
    push_cast
    rw [hnum, div_div, show (t₀ : ℝ) * (q * q.den) - s₀ * q.den = q.den * (t₀ * q - s₀) by ring,
      show (n : ℝ) * (q.den * (c * q + d)) = q.den * (n * (c * q + d)) by ring,
      mul_div_mul_left _ _ (hden0 q)]
  have hηn : η / n = ((t₀ : ℝ) * ξ - s₀) / (n * (c * ξ + d)) := by
    rw [hηdef]
    push_cast
    rw [div_div, mul_comm _ (n : ℝ)]
    ring
  have hcoe : Tendsto (fun q : ℚ => (q : ℝ)) G (𝓝 ξ) :=
    (tendsto_comap.mono_right nhdsWithin_le_nhds).mono_left inf_le_left
  have hlin : Tendsto (fun q : ℚ => (c : ℝ) * q + d) G (𝓝 ((c : ℝ) * ξ + d)) :=
    (tendsto_const_nhds.mul hcoe).add tendsto_const_nhds
  have hcls : ∀ᶠ q in G, cls q = r := mem_inf_of_right (mem_principal_self _)
  have hne : ∀ᶠ q : ℚ in G, (c : ℝ) * q + d ≠ 0 := hlin.eventually_ne hden
  have hφ : Tendsto φ G (ratNear (η / n)) := by
    refine tendsto_comap_iff.mpr (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have h : Tendsto (fun q : ℚ => ((t₀ : ℝ) * q - s₀) / (n * (c * q + d))) G (𝓝 (η / n)) := by
        rw [hηn]
        exact ((tendsto_const_nhds.mul hcoe).sub tendsto_const_nhds).div
          (tendsto_const_nhds.mul hlin) (mul_ne_zero hn'.ne' hden)
      refine h.congr' ?_
      filter_upwards [hcls] with q hq
      exact (hφval hq).symm
    · exact Eventually.of_forall fun q => ((hη.div_natCast hn.ne').ne_rat (φ q)).symm
  have hratio : Tendsto (fun q : ℚ => |(c : ℝ) * ξ + d| / |(c : ℝ) * q + d|) G (𝓝 1) := by
    have h := (tendsto_const_nhds (x := |(c : ℝ) * ξ + d|)).div hlin.abs (abs_ne_zero.mpr hden)
    rwa [div_self (abs_ne_zero.mpr hden)] at h
  have hkey : ∀ᶠ q in G, (n : ℝ) * quality ξ q * (|(c : ℝ) * ξ + d| / |(c : ℝ) * q + d|) ≤
      quality (η / n) (φ q) := by
    filter_upwards [hcls, hne] with q hq hq0
    have hqξ : (q : ℝ) - ξ ≠ 0 := sub_ne_zero.mpr (hξ.ne_rat q).symm
    have hBne : (c * q.num + d * q.den : ℤ) ≠ 0 := by
      intro h0
      have h := hB q
      rw [h0, Int.cast_zero] at h
      exact mul_ne_zero (hden0 q) hq0 h.symm
    have hφden : ((φ q).den : ℝ) ≤ q.den * |(c : ℝ) * q + d| := by
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hBne)
        (Int.natCast_dvd.mp (Rat.den_dvd ((t₀ * q.num - s₀ * q.den) / n) (c * q.num + d * q.den)))
      have h2 : ((φ q).den : ℝ) ≤ |((c * q.num + d * q.den : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast h1
      rwa [hB, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < q.den)] at h2
    have hdist : ((φ q : ℚ) : ℝ) - η / n = ((q : ℝ) - ξ) / (n * (c * q + d) * (c * ξ + d)) := by
      rw [hφval hq, hηn, div_sub_div _ _ (mul_ne_zero hn'.ne' hq0) (mul_ne_zero hn'.ne' hden),
        div_eq_div_iff (mul_ne_zero (mul_ne_zero hn'.ne' hq0) (mul_ne_zero hn'.ne' hden))
          (mul_ne_zero (mul_ne_zero hn'.ne' hq0) hden)]
      linear_combination ((n : ℝ) ^ 2 * ((q : ℝ) - ξ) * (c * q + d) * (c * ξ + d)) * hbez'
    have hA : 0 < |(c : ℝ) * ξ + d| := abs_pos.mpr hden
    have hQ : 0 < |(c : ℝ) * q + d| := abs_pos.mpr hq0
    have hδ : 0 < |(q : ℝ) - ξ| := abs_pos.mpr hqξ
    have hD : (0 : ℝ) < q.den := by positivity
    have hφpos : 0 < |((φ q : ℚ) : ℝ) - η / n| := by
      rw [hdist]
      exact abs_pos.mpr (div_ne_zero hqξ (mul_ne_zero (mul_ne_zero hn'.ne' hq0) hden))
    calc (n : ℝ) * quality ξ q * (|(c : ℝ) * ξ + d| / |(c : ℝ) * q + d|)
        = 1 / (((q.den : ℝ) * |(c : ℝ) * q + d|) ^ 2 * |((φ q : ℚ) : ℝ) - η / n|) := by
          rw [hdist, abs_div, abs_mul, abs_mul, abs_of_pos hn']
          simp only [quality]
          field_simp
      _ ≤ quality (η / n) (φ q) := by
          simp only [quality]
          apply one_div_le_one_div_of_le (by positivity)
          gcongr
  have hfreq : ∃ᶠ q in G, 0 ≤ (n : EReal) * ((quality ξ q : ℝ) : EReal) :=
    (Eventually.of_forall fun q => by
      rw [← EReal.coe_natCast, ← EReal.coe_mul]
      exact EReal.coe_nonneg.mpr (by positivity)).frequently
  have hv : 0 ≤ᶠ[G] fun q : ℚ => ((|(c : ℝ) * ξ + d| / |(c : ℝ) * q + d| : ℝ) : EReal) :=
    Eventually.of_forall fun q => EReal.coe_nonneg.mpr (by positivity)
  calc (n : EReal) * nLagrangeApproximability 1 ξ
      = (n : EReal) * limsup (fun q => ((quality ξ q : ℝ) : EReal)) G := by rw [hGL]
    _ = limsup (fun q => (n : EReal) * ((quality ξ q : ℝ) : EReal)) G :=
        (EReal.limsup_const_mul_of_nonneg_of_ne_top (by positivity) (EReal.natCast_ne_top n)).symm
    _ = limsup (fun q => (n : EReal) * ((quality ξ q : ℝ) : EReal)) G *
          liminf (fun q : ℚ => ((|(c : ℝ) * ξ + d| / |(c : ℝ) * q + d| : ℝ) : EReal)) G := by
        rw [(EReal.tendsto_coe.mpr hratio).liminf_eq, EReal.coe_one, mul_one]
    _ ≤ limsup ((fun q => (n : EReal) * ((quality ξ q : ℝ) : EReal)) *
          fun q : ℚ => ((|(c : ℝ) * ξ + d| / |(c : ℝ) * q + d| : ℝ) : EReal)) G :=
        EReal.le_limsup_mul hfreq hv
    _ ≤ limsup (fun q => ((quality (η / n) (φ q) : ℝ) : EReal)) G := by
        refine limsup_le_limsup (hkey.mono fun q hq => ?_)
        simp only [Pi.mul_apply]
        rw [← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact hq
    _ ≤ limsup (fun z => ((quality (η / n) z : ℝ) : EReal)) (ratNear (η / n)) :=
        hφ.limsup_comp_le_limsup (u := fun z => ((quality (η / n) z : ℝ) : EReal))
    _ = nLagrangeApproximability 1 (η / n) := (nLagrangeApproximability_one _).symm

-- Common factors only shrink the terms, so the coprime pairs carry the supremum.
private lemma markoff_one_eq_iSup_coprime (x x' : ℝ) :
    nMarkoffApproximability 1 x x' =
      ⨆ p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}, ((mterm x x' p.1 : ℝ) : EReal) := by
  rw [markoff_one_eq]
  apply le_antisymm
  · refine iSup_le fun p => ?_
    obtain ⟨⟨s, t⟩, hp⟩ := p
    have hg : 0 < Int.gcd s t := Int.gcd_pos_iff.mpr (by
      by_contra h
      simp only [not_or, not_not] at h
      exact hp (Prod.ext h.1 h.2))
    obtain ⟨g, s₀, t₀, hg0, hcop, rfl, rfl⟩ := Int.exists_gcd_one' hg
    calc ((mterm x x' (s₀ * g, t₀ * g) : ℝ) : EReal) ≤ ((mterm x x' (s₀, t₀) : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff, mterm_mul]
          exact div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast hg0))
      _ ≤ _ := le_iSup (fun p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1} =>
          ((mterm x x' p.1 : ℝ) : EReal)) ⟨(s₀, t₀), hcop⟩
  · refine iSup_le fun p => ?_
    have hp : p.1 ≠ 0 := by
      intro h
      have h' := p.2
      rw [h] at h'
      simp at h'
    exact le_iSup (fun p : {p : ℤ × ℤ // p ≠ 0} => ((mterm x x' p.1 : ℝ) : EReal)) ⟨p.1, hp⟩

-- The Markoff step: a residue class of coprime pairs modulo `n` carrying the Markoff value is
-- moved by a Möbius map of determinant `1` to pairs whose first entries are divisible by `n`.
private lemma exists_markoff_mul_le {ξ ξ' : ℝ} (hξ : Irrational ξ) (hξ' : Irrational ξ')
    (hne : ξ ≠ ξ') {n : ℕ} (hn : 0 < n) :
    ∃ η η' : ℝ, Irrational η ∧ Irrational η' ∧ η ≠ η' ∧
      nMarkoffApproximability 1 η η' = nMarkoffApproximability 1 ξ ξ' ∧
      (n : EReal) * nMarkoffApproximability 1 ξ ξ' ≤
        nMarkoffApproximability 1 (η / n) (η' / n) := by
  have : NeZero n := ⟨hn.ne'⟩
  let cls : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1} → ZMod n × ZMod n :=
    fun p => ((p.1.1 : ZMod n), (p.1.2 : ZMod n))
  obtain ⟨r, hr⟩ := exists_iSup_fiber_eq
    (fun p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1} => ((mterm ξ ξ' p.1 : ℝ) : EReal)) cls
  have hM := markoff_one_eq_iSup_coprime ξ ξ'
  obtain ⟨⟨⟨s₀, t₀⟩, hcop⟩, hp₀⟩ : ∃ p₀, cls p₀ = r := by
    by_contra h
    have hbot : (⨆ (p) (_ : cls p = r), ((mterm ξ ξ' p.1 : ℝ) : EReal)) = ⊥ :=
      iSup₂_eq_bot.mpr fun p hp => absurd ⟨p, hp⟩ h
    have h0 := markoff_one_nonneg ξ ξ'
    rw [hM, ← hr, hbot] at h0
    exact absurd h0 (by simp)
  obtain ⟨c, d, hbez⟩ : ∃ c d : ℤ, s₀ * c + t₀ * d = 1 :=
    ⟨Int.gcdA s₀ t₀, Int.gcdB s₀ t₀, by
      have h := Int.gcd_eq_gcd_ab s₀ t₀
      rw [hcop] at h
      exact_mod_cast h.symm⟩
  have hbez' : (s₀ : ℝ) * c + t₀ * d = 1 := by exact_mod_cast hbez
  have hdet : t₀ * d - -s₀ * c = 1 := by linear_combination hbez
  have hdet0 : t₀ * d - -s₀ * c ≠ 0 := by rw [hdet]; exact one_ne_zero
  have hdet1 : |t₀ * d - -s₀ * c| = 1 := by rw [hdet, abs_one]
  have hden : (c : ℝ) * ξ + d ≠ 0 := mobius_den_ne hξ hdet0
  have hden' : (c : ℝ) * ξ' + d ≠ 0 := mobius_den_ne hξ' hdet0
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = ((t₀ : ℝ) * ξ + ((-s₀ : ℤ) : ℝ)) / (c * ξ + d) := ⟨_, rfl⟩
  obtain ⟨η', hη'def⟩ : ∃ η' : ℝ, η' = ((t₀ : ℝ) * ξ' + ((-s₀ : ℤ) : ℝ)) / (c * ξ' + d) :=
    ⟨_, rfl⟩
  have hηne : η ≠ η' := by
    intro h
    apply hne
    rw [hηdef, hη'def, div_eq_div_iff hden hden'] at h
    push_cast at h
    linear_combination h - (ξ - ξ') * hbez'
  refine ⟨η, η', hηdef ▸ irrational_mobius hξ hdet0, hη'def ▸ irrational_mobius hξ' hdet0, hηne,
    hηdef ▸ hη'def ▸ nMarkoffApproximability_one_unimodular t₀ (-s₀) c d hdet1 hden hden', ?_⟩
  have hpos : (0 : EReal) < n := by exact_mod_cast hn
  rw [hM, ← hr, mul_comm, ← EReal.le_div_iff_mul_le hpos (EReal.natCast_ne_top n)]
  refine iSup₂_le fun p hp => ?_
  rw [EReal.le_div_iff_mul_le hpos (EReal.natCast_ne_top n)]
  obtain ⟨⟨s, t⟩, hst⟩ := p
  -- `n` divides `t₀ s - s₀ t`.
  have hdvd : (n : ℤ) ∣ t₀ * s - s₀ * t := by
    have hq' : cls ⟨(s, t), hst⟩ = cls ⟨(s₀, t₀), hcop⟩ := hp.trans hp₀.symm
    have h1 : (s : ZMod n) = (s₀ : ZMod n) := congrArg Prod.fst hq'
    have h2 : (t : ZMod n) = (t₀ : ZMod n) := congrArg Prod.snd hq'
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul, h1, h2]
    ring
  obtain ⟨k, hk⟩ := hdvd
  have hpair : ((k, c * s + d * t) : ℤ × ℤ) ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.mp h0
    have hs : s = 0 := by linear_combination (-s) * hbez + d * hk + s₀ * h2 + d * n * h1
    have ht : t = 0 := by linear_combination (-t) * hbez - c * hk + t₀ * h2 - c * n * h1
    have hst' : Int.gcd s t = 1 := hst
    rw [hs, ht] at hst'
    simp at hst'
  have hmob : mterm η η' ((n : ℤ) * k, c * s + d * t) =
      mterm ξ ξ' (d * ((n : ℤ) * k) - -s₀ * (c * s + d * t),
        -c * ((n : ℤ) * k) + t₀ * (c * s + d * t)) := by
    rw [hηdef, hη'def]
    exact mterm_mobius hdet1 hden hden' _ _
  have hback : ((d * ((n : ℤ) * k) - -s₀ * (c * s + d * t),
      -c * ((n : ℤ) * k) + t₀ * (c * s + d * t)) : ℤ × ℤ) = (s, t) := by
    ext
    · linear_combination (-d) * hk + s * hbez
    · linear_combination c * hk + t * hbez
  calc ((mterm ξ ξ' (s, t) : ℝ) : EReal) * n
      = ((mterm (η / n) (η' / n) (k, c * s + d * t) : ℝ) : EReal) := by
        rw [mterm_div η η' hn, hmob, hback, EReal.coe_mul, EReal.coe_natCast, mul_comm]
    _ ≤ nMarkoffApproximability 1 (η / n) (η' / n) := by
        rw [markoff_one_eq]
        exact le_iSup (fun p : {p : ℤ × ℤ // p ≠ 0} =>
          ((mterm (η / n) (η' / n) p.1 : ℝ) : EReal)) ⟨_, hpair⟩

/-! ### Scaled classical values in the $n$-spectra -/

/-- **Scaled classical Lagrange values are $n$-Lagrange values.** Let $n \ge 1$ be a natural
number, let $\xi$ be an irrational real number, and let $\lambda_k$ be the $k$-Lagrange
approximability, so that $\lambda_1$ is the classical one. Then there is an irrational real
number $\zeta$ with $\lambda_n(\zeta) = n\,\lambda_1(\xi)$, in the extended reals.

Source: [B. Dong, S. Dupont, E. M. O'Dorney and W. T. Waitkus, *Raney Transducers and the Lowest
Point of the n-Lagrange Spectrum* (Proposition 13 and its proof, p. 9)][dong2025raney], stated
there as the inclusion of $n$ times the classical Lagrange spectrum in the $n$-Lagrange spectrum,
when $\lambda_1(\xi)$ is finite; the case $\lambda_1(\xi) = \infty$ is derived here. -/
public theorem exists_nLagrangeApproximability_eq_mul {ξ : ℝ} (hξ : Irrational ξ) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ ζ : ℝ, Irrational ζ ∧ nLagrangeApproximability n ζ = n * nLagrangeApproximability 1 ξ := by
  obtain ⟨η, hη, hηξ, hlow⟩ := exists_lagrange_mul_le hξ hn
  have hn0 : n ≠ 0 := by omega
  have hζ : Irrational (η / n) := hη.div_natCast hn0
  have hζ₁ : Irrational (η / n + 1) := by simpa using hζ.add_intCast 1
  refine ⟨η / n, hζ, ?_⟩
  rw [(nApproximability_eq_sup_divisors n hn (η / n) (η / n + 1) hζ hζ₁ (by simp)).1]
  apply le_antisymm
  · refine Finset.sup_le fun g hg => ?_
    obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hg).1
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hn0 (by simp [hk, h])
    have hg0 : (g : ℝ) ≠ 0 := by
      have : g ≠ 0 := fun h => hn0 (by simp [hk, h])
      exact_mod_cast this
    have hgx : (g : ℝ) * (η / n) = η / k := by
      rw [hk]
      push_cast
      field_simp
    rw [hgx]
    calc nLagrangeApproximability 1 (η / k) ≤ k * nLagrangeApproximability 1 η :=
          nLagrangeApproximability_one_div_le η hk0
      _ ≤ n * nLagrangeApproximability 1 η :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) ⟨g, by
            rw [hk, mul_comm]⟩)) (lagrange_one_nonneg η)
      _ = n * nLagrangeApproximability 1 ξ := by rw [hηξ]
  · calc (n : EReal) * nLagrangeApproximability 1 ξ ≤ nLagrangeApproximability 1 (η / n) := hlow
      _ = nLagrangeApproximability 1 ((1 : ℕ) * (η / n)) := by simp
      _ ≤ n.divisors.sup (fun g => nLagrangeApproximability 1 (g * (η / n))) :=
          Finset.le_sup (f := fun g : ℕ => nLagrangeApproximability 1 (g * (η / n)))
            (Nat.one_mem_divisors.mpr hn0)

/-- **Scaled classical Markoff values are $n$-Markoff values.** Let $n \ge 1$ be a natural
number, let $\xi \ne \xi'$ be irrational real numbers, and let $\mu_k$ be the $k$-Markoff
approximability, so that $\mu_1$ is the classical one. Then there are distinct irrational real
numbers $\zeta$ and $\zeta'$ with $\mu_n(\zeta, \zeta') = n\,\mu_1(\xi, \xi')$, in the extended
reals.

Source: [B. Dong, S. Dupont, E. M. O'Dorney and W. T. Waitkus, *Raney Transducers and the Lowest
Point of the n-Lagrange Spectrum* (Proposition 13 and its proof, p. 9)][dong2025raney], stated
there as the inclusion of $n$ times the classical Markoff spectrum in the $n$-Markoff spectrum,
when $\mu_1(\xi, \xi')$ is finite; the case $\mu_1(\xi, \xi') = \infty$ is derived here. -/
public theorem exists_nMarkoffApproximability_eq_mul {ξ ξ' : ℝ} (hξ : Irrational ξ)
    (hξ' : Irrational ξ') (hne : ξ ≠ ξ') {n : ℕ} (hn : 1 ≤ n) :
    ∃ ζ ζ' : ℝ, Irrational ζ ∧ Irrational ζ' ∧ ζ ≠ ζ' ∧
      nMarkoffApproximability n ζ ζ' = n * nMarkoffApproximability 1 ξ ξ' := by
  obtain ⟨η, η', hη, hη', hηne, hηξ, hlow⟩ := exists_markoff_mul_le hξ hξ' hne hn
  have hn0 : n ≠ 0 := by omega
  have hζ : Irrational (η / n) := hη.div_natCast hn0
  have hζ' : Irrational (η' / n) := hη'.div_natCast hn0
  have hζne : η / n ≠ η' / n := fun h =>
    hηne ((div_left_inj₀ (by exact_mod_cast hn0 : (n : ℝ) ≠ 0)).mp h)
  refine ⟨η / n, η' / n, hζ, hζ', hζne, ?_⟩
  rw [(nApproximability_eq_sup_divisors n hn (η / n) (η' / n) hζ hζ' hζne).2]
  apply le_antisymm
  · refine Finset.sup_le fun g hg => ?_
    obtain ⟨k, hk⟩ := (Nat.mem_divisors.mp hg).1
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => hn0 (by simp [hk, h])
    have hg0 : (g : ℝ) ≠ 0 := by
      have : g ≠ 0 := fun h => hn0 (by simp [hk, h])
      exact_mod_cast this
    have hgx (y : ℝ) : (g : ℝ) * (y / n) = y / k := by
      rw [hk]
      push_cast
      field_simp
    rw [hgx, hgx]
    calc nMarkoffApproximability 1 (η / k) (η' / k) ≤ k * nMarkoffApproximability 1 η η' :=
          nMarkoffApproximability_one_div_le η η' hk0
      _ ≤ n * nMarkoffApproximability 1 η η' :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd (by omega) ⟨g, by
            rw [hk, mul_comm]⟩)) (markoff_one_nonneg η η')
      _ = n * nMarkoffApproximability 1 ξ ξ' := by rw [hηξ]
  · calc (n : EReal) * nMarkoffApproximability 1 ξ ξ' ≤
          nMarkoffApproximability 1 (η / n) (η' / n) := hlow
      _ = nMarkoffApproximability 1 ((1 : ℕ) * (η / n)) ((1 : ℕ) * (η' / n)) := by simp
      _ ≤ n.divisors.sup (fun g => nMarkoffApproximability 1 (g * (η / n)) (g * (η' / n))) :=
          Finset.le_sup (f := fun g : ℕ => nMarkoffApproximability 1 (g * (η / n)) (g * (η' / n)))
            (Nat.one_mem_divisors.mpr hn0)

/-- **Scaled classical spectra lie in the $n$-spectra.** Let $n \ge 1$ be a natural number and
write $L_k$ and $M_k$ for the $k$-Lagrange and $k$-Markoff spectra, so that $L_1$ and $M_1$
are the classical Lagrange and Markoff spectra. Then $n\alpha \in L_n$ for every
$\alpha \in L_1$ and $n\alpha \in M_n$ for every $\alpha \in M_1$; that is,
$n L_1 \subseteq L_n$ and $n M_1 \subseteq M_n$.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 13 (`integers-2025-A47-prop-13`). -/
public theorem smul_spectrum_subset_nSpectrum (n : ℕ) (hn : 1 ≤ n) :
    (fun α => (n : ℝ) * α) '' nLagrangeSpectrum 1 ⊆ nLagrangeSpectrum n ∧
      (fun α => (n : ℝ) * α) '' nMarkoffSpectrum 1 ⊆ nMarkoffSpectrum n := by
  constructor
  · rintro _ ⟨α, ⟨ξ, hξ, hα⟩, rfl⟩
    obtain ⟨ζ, hζ, hval⟩ := exists_nLagrangeApproximability_eq_mul hξ hn
    exact ⟨ζ, hζ, by rw [hval, hα, EReal.coe_mul, EReal.coe_natCast]⟩
  · rintro _ ⟨α, ⟨ξ, ξ', hξ, hξ', hne, hα⟩, rfl⟩
    obtain ⟨ζ, ζ', hζ, hζ', hζne, hval⟩ := exists_nMarkoffApproximability_eq_mul hξ hξ' hne hn
    exact ⟨ζ, ζ', hζ, hζ', hζne, by rw [hval, hα, EReal.coe_mul, EReal.coe_natCast]⟩

end MetaMathlibExt
