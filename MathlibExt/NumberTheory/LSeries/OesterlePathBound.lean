/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerValueBound
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber

/-!
# Oesterlé's (3.5.4): the partial Euler product on the path `Δ`

Under Oesterlé's condition (C2), let `V > 1` and `P` be a finite set of primes below `U`, with
`α'_p = β'_p = 0` for every `p ∈ P`, and suppose that among the primes below `U` outside `P`, all
Euler factors are identically one except possibly at a single prime, which must be at least `V`
(`MetaMathlibExt.OesterleFundamentalIdentity.LocalShapeBelow`). Then for `Re s ≥ 3/4`
`|G(U, s)| ≤ (1 + V^{-1/2})² / (1 - V^{-1/4})⁴ ∏_{p ∈ P} (1 - p^{-1/4})^{-2} |G(U, 1)|`
(`MetaMathlibExt.OesterleFundamentalIdentity.norm_partialEuler_le_of_three_quarters_le`).
Its instance at `P = P_U(d)` and `V = (d/4)^{1/h}`, with the supremum over the path `Δ`, is
`MetaMathlibExt.OesterleFundamentalIdentity.norm_partialEuler_le_and_sSup_path_le`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex

variable {α β α' β' : ℕ → ℂ}

-- `p^{-1/2} = (p^{-1/4})²` and `p^{-1/4} < 1` for `p > 1`.
private lemma rpow_quarter_facts {x : ℝ} (hx : 1 < x) :
    x ^ (-(1 / 2 : ℝ)) = (x ^ (-(1 / 4 : ℝ))) ^ 2 ∧ 0 ≤ x ^ (-(1 / 4 : ℝ)) ∧
      x ^ (-(1 / 4 : ℝ)) < 1 := by
  refine ⟨?_, by positivity, Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  norm_num

-- Norm bounds for `c p^{-s}` on `Re s ≥ 3/4` and at `s = 1`, with `t = p^{-1/4}`.
private lemma coeff_bounds {c : ℂ} {p : ℕ} (hp : p.Prime) (hc : ‖c‖ ≤ √p) {s : ℂ}
    (hs : 3 / 4 ≤ s.re) :
    ‖c * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) ∧
      ‖c * (p : ℂ) ^ (-(1 : ℂ))‖ ≤ ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 := norm_coeff_mul_cpow_le hp hc s
  have h2 := norm_coeff_mul_cpow_le hp hc 1
  rw [one_re] at h2
  rw [← (rpow_quarter_facts (by exact_mod_cast hp.one_lt)).1]
  exact ⟨h1.trans (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)),
    h2.trans (by norm_num)⟩

private lemma norm_one_add_le {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) : ‖1 + x‖ ≤ 1 + r :=
  (norm_add_le _ _).trans (by rw [norm_one]; linarith)

private lemma le_norm_one_add {x : ℂ} {r : ℝ} (hx : ‖x‖ ≤ r) : 1 - r ≤ ‖1 + x‖ := by
  have := norm_sub_le (1 + x) x
  rw [add_sub_cancel_right, norm_one] at this
  linarith

-- At a prime of `P` (polynomial factor): `|G_p(s)| ≤ (1 - t)^{-2} |G_p(1)|` on `Re s ≥ 3/4`.
private lemma norm_eulerFactor_le_poly
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) (h0 : α' p = 0) (h0' : β' p = 0) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖eulerFactor α β α' β' p s‖ ≤
      ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹ * ‖eulerFactor α β α' β' p 1‖ := by
  obtain ⟨ha, hb, -, -⟩ := hC2 p hp
  obtain ⟨-, ht0, ht1⟩ := rpow_quarter_facts (x := (p : ℝ)) (by exact_mod_cast hp.one_lt)
  set t := (p : ℝ) ^ (-(1 / 4 : ℝ))
  obtain ⟨a1, a2⟩ := coeff_bounds hp ha hs
  obtain ⟨b1, b2⟩ := coeff_bounds hp hb hs
  have hu : ‖eulerFactor α β α' β' p s‖ ≤ (1 + t) * (1 + t) := by
    simp only [eulerFactor, h0, h0', zero_mul, add_zero, mul_one, div_one, norm_mul]
    exact mul_le_mul (norm_one_add_le a1) (norm_one_add_le b1) (norm_nonneg _) (by linarith)
  have hl : (1 - t ^ 2) * (1 - t ^ 2) ≤ ‖eulerFactor α β α' β' p 1‖ := by
    simp only [eulerFactor, h0, h0', zero_mul, add_zero, mul_one, div_one, norm_mul]
    exact mul_le_mul (le_norm_one_add a2) (le_norm_one_add b2) (by nlinarith) (norm_nonneg _)
  have h1t : 0 < 1 - t := by linarith
  calc ‖eulerFactor α β α' β' p s‖ ≤ (1 + t) * (1 + t) := hu
    _ = ((1 - t) ^ 2)⁻¹ * ((1 - t ^ 2) * (1 - t ^ 2)) := by
        field_simp
        ring
    _ ≤ ((1 - t) ^ 2)⁻¹ * ‖eulerFactor α β α' β' p 1‖ :=
        mul_le_mul_of_nonneg_left hl (by positivity)

-- At any prime: `|G_p(s)| ≤ (1 + t²)² / (1 - t)⁴ · |G_p(1)|` on `Re s ≥ 3/4`.
private lemma norm_eulerFactor_le_gen
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖eulerFactor α β α' β' p s‖ ≤
      (1 + ((p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2) ^ 2 / (1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 4 *
        ‖eulerFactor α β α' β' p 1‖ := by
  obtain ⟨ha, hb, ha', hb'⟩ := hC2 p hp
  obtain ⟨-, ht0, ht1⟩ := rpow_quarter_facts (x := (p : ℝ)) (by exact_mod_cast hp.one_lt)
  set t := (p : ℝ) ^ (-(1 / 4 : ℝ))
  obtain ⟨a1, a2⟩ := coeff_bounds hp ha hs
  obtain ⟨b1, b2⟩ := coeff_bounds hp hb hs
  obtain ⟨c1, c2⟩ := coeff_bounds hp ha' hs
  obtain ⟨d1, d2⟩ := coeff_bounds hp hb' hs
  have h1t : 0 < 1 - t := by linarith
  have ht2 : t ^ 2 < 1 := by nlinarith
  have h1t2 : 0 < 1 - t ^ 2 := by linarith
  have hu : ‖eulerFactor α β α' β' p s‖ ≤ (1 + t) * (1 + t) / ((1 - t) * (1 - t)) := by
    rw [eulerFactor, norm_div, norm_mul, norm_mul]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (norm_one_add_le a1) (norm_one_add_le b1) (norm_nonneg _) (by linarith))
      (by positivity)
      (mul_le_mul (le_norm_one_add c1) (le_norm_one_add d1) h1t.le (norm_nonneg _))
  have hl : (1 - t ^ 2) * (1 - t ^ 2) / ((1 + t ^ 2) * (1 + t ^ 2)) ≤
      ‖eulerFactor α β α' β' p 1‖ := by
    rw [eulerFactor, norm_div, norm_mul, norm_mul]
    have hD : 0 < ‖1 + α' p * (p : ℂ) ^ (-(1 : ℂ))‖ * ‖1 + β' p * (p : ℂ) ^ (-(1 : ℂ))‖ :=
      mul_pos (by linarith [le_norm_one_add c2]) (by linarith [le_norm_one_add d2])
    exact div_le_div₀ (by positivity)
      (mul_le_mul (le_norm_one_add a2) (le_norm_one_add b2) h1t2.le (norm_nonneg _)) hD
      (mul_le_mul (norm_one_add_le c2) (norm_one_add_le d2) (norm_nonneg _) (by positivity))
  calc ‖eulerFactor α β α' β' p s‖ ≤ (1 + t) * (1 + t) / ((1 - t) * (1 - t)) := hu
    _ = (1 + t ^ 2) ^ 2 / (1 - t) ^ 4 *
          ((1 - t ^ 2) * (1 - t ^ 2) / ((1 + t ^ 2) * (1 + t ^ 2))) := by
        field_simp
        ring
    _ ≤ (1 + t ^ 2) ^ 2 / (1 - t) ^ 4 * ‖eulerFactor α β α' β' p 1‖ :=
        mul_le_mul_of_nonneg_left hl (by positivity)


-- `t ↦ (1 + t²)² / (1 - t)⁴` is monotone on `[0, 1)` and at least `1` there.
private lemma alpha4_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    (1 + x ^ 2) ^ 2 / (1 - x) ^ 4 ≤ (1 + y ^ 2) ^ 2 / (1 - y) ^ 4 ∧
      1 ≤ (1 + y ^ 2) ^ 2 / (1 - y) ^ 4 := by
  have h1y : 0 < 1 - y := by linarith
  have h1x : 0 < 1 - x := by linarith
  refine ⟨div_le_div₀ (by positivity) (by gcongr) (by positivity) (by gcongr), ?_⟩
  rw [le_div_iff₀ (by positivity), one_mul]
  have : (1 - y) ^ 4 ≤ 1 := pow_le_one₀ h1y.le (by linarith)
  nlinarith [sq_nonneg (y ^ 2)]

/-- **Oesterlé's (3.5.4).** Let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2),
`|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, let
`G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` be the Euler
factors and
`G(U, s) = ∏_{p<U} G_p(s)` the partial Euler product. Let `V > 1` and `P` be a finite set of
primes below `U`, with `α'_p = β'_p = 0` for every `p ∈ P`. Among the primes below `U` outside
`P`, all factors are identically one except possibly at a single prime, which must be at least `V`
(`LocalShapeBelow`). Then for every `s` with `Re s ≥ 3/4` (in particular on Oesterlé's path `Δ`,
whose points have real part at least `1 - η ≥ 3/4`)
`|G(U, s)| ≤ α₄ ∏_{p ∈ P} (1 - p^{-1/4})^{-2} |G(U, 1)|` with
`α₄ = (1 + V^{-1/2})² / (1 - V^{-1/4})⁴`.

At `p ∈ P` the factor is a polynomial and `|G_p(s)| ≤ (1 + p^{-1/4})² = (1 - p^{-1/4})^{-2}
(1 - p^{-1/2})² ≤ (1 - p^{-1/4})^{-2} |G_p(1)|`; at the remaining prime `p₀ ≥ V`,
`|G_{p₀}(s)| ≤ (1 + p₀^{-1/2})² / (1 - p₀^{-1/4})⁴ |G_{p₀}(1)| ≤ α₄ |G_{p₀}(1)|` (recomputed).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, (3.5.4) (p. 318), with `P(d)` restricted
to the primes below `U`. -/
theorem norm_partialEuler_le_of_three_quarters_le
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {P : Finset ℕ} {U V : ℝ} (hV : 1 < V) (hshape : LocalShapeBelow α β α' β' P U V)
    {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖partialEuler α β α' β' U s‖ ≤
      (1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4 *
        (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹) * ‖partialEuler α β α' β' U 1‖ := by
  classical
  obtain ⟨hP, hrest, huniq⟩ := hshape
  obtain ⟨hV2, hV0, hV1⟩ := rpow_quarter_facts hV
  set S := (Finset.range ⌈U⌉₊).filter Nat.Prime
  have hPS : P ⊆ S := fun p hp => by
    obtain ⟨hpp, hpU, -⟩ := hP p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_ceil.2 hpU), hpp⟩
  set A := (S \ P).filter fun p : ℕ => ¬ ∀ s, eulerFactor α β α' β' p s = 1
  have hA : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    simp only [A, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, Nat.lt_ceil] at hp hq
    exact huniq p q hp.1.1.2 hq.1.1.2 hp.1.1.1 hq.1.1.1 hp.1.2 hq.1.2 hp.2 hq.2
  have hsplit : ∀ z : ℂ, partialEuler α β α' β' U z = (∏ p ∈ P, eulerFactor α β α' β' p z) *
      ∏ p ∈ A, eulerFactor α β α' β' p z := by
    intro z
    have hrest1 : ∀ p ∈ (S \ P).filter (fun p : ℕ => ¬ ¬ ∀ s, eulerFactor α β α' β' p s = 1),
        eulerFactor α β α' β' p z = 1 := fun p hp => (not_not.1 (Finset.mem_filter.1 hp).2) z
    unfold partialEuler
    rw [← Finset.prod_sdiff hPS, mul_comm, ← Finset.prod_filter_mul_prod_filter_not (S \ P)
      (fun p : ℕ => ¬ ∀ s, eulerFactor α β α' β' p s = 1), Finset.prod_eq_one hrest1, mul_one]
  set a4 := (1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4
  have ha4 : a4 = (1 + (V ^ (-(1 / 4 : ℝ))) ^ 2) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4 := by
    simp only [a4]; rw [hV2]
  have hAb : ‖∏ p ∈ A, eulerFactor α β α' β' p s‖ ≤ a4 * ‖∏ p ∈ A, eulerFactor α β α' β' p 1‖ := by
    rcases Finset.card_le_one_iff_subset_singleton.1 hA with ⟨p₀, hp₀⟩
    rcases Finset.subset_singleton_iff.1 hp₀ with h | h
    · rw [h, Finset.prod_empty, Finset.prod_empty, norm_one, mul_one, ha4]
      exact (alpha4_mono hV0 le_rfl hV1).2
    · have hmem : p₀ ∈ A := by rw [h]; exact Finset.mem_singleton_self p₀
      simp only [A, S, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range] at hmem
      have hpp := hmem.1.1.2
      have hVp : V ≤ (p₀ : ℝ) :=
        (hrest p₀ hpp (Nat.lt_ceil.1 hmem.1.1.1) hmem.1.2).resolve_right hmem.2
      rw [h, Finset.prod_singleton, Finset.prod_singleton]
      refine (norm_eulerFactor_le_gen hC2 hpp hs).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      obtain ⟨-, hp0, hp1⟩ := rpow_quarter_facts (x := (p₀ : ℝ)) (by exact_mod_cast hpp.one_lt)
      rw [ha4]
      exact (alpha4_mono hp0 (Real.rpow_le_rpow_of_nonpos (by linarith) hVp (by norm_num))
        hV1).1
  have hPb : ∏ p ∈ P, ‖eulerFactor α β α' β' p s‖ ≤
      (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹) * ∏ p ∈ P, ‖eulerFactor α β α' β' p 1‖ := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => by
      obtain ⟨hpp, -, h0, h0'⟩ := hP p hp
      exact norm_eulerFactor_le_poly hC2 hpp h0 h0' hs
  rw [hsplit s, hsplit 1, norm_mul, norm_mul, norm_prod P, norm_prod P]
  have ha40 : 0 ≤ a4 := by positivity
  have hc0 : 0 ≤ ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun _ _ => by positivity
  calc (∏ p ∈ P, ‖eulerFactor α β α' β' p s‖) * ‖∏ p ∈ A, eulerFactor α β α' β' p s‖
      ≤ ((∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹) *
          ∏ p ∈ P, ‖eulerFactor α β α' β' p 1‖) *
          (a4 * ‖∏ p ∈ A, eulerFactor α β α' β' p 1‖) :=
        mul_le_mul hPb hAb (norm_nonneg _) (mul_nonneg hc0
          (Finset.prod_nonneg fun p _ => norm_nonneg (eulerFactor α β α' β' p 1)))
    _ = _ := by ring

/-- **The partial Euler product on the path `Δ`.** Let `-d` be a fundamental discriminant with
`d > 4`, `h = h(-d)` its Gauss class number, `U > 1`, `V = (d/4)^{1/h}`, `P(d)` the set of primes
dividing `d` other than the largest one and `P_U(d) = {p ∈ P(d) : p < U}`. Let
`α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2), `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, let
`G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` be the Euler
factors and `G(U, s) = ∏_{p<U} G_p(s)`. Suppose that `α'_p = β'_p = 0` for every `p ∈ P_U(d)`, so
that `G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s})` there, that every other prime `p < U` satisfies
`G_p = 1` or is at least `V`, and that at most one prime `p < U` outside `P_U(d)` has `G_p ≠ 1`.
Suppose `V > 1`. Then for every `s` with `Re s ≥ 3/4`
`|G(U, s)| ≤ α₄ ∏_{p ∈ P_U(d)} (1 - p^{-1/4})^{-2} |G(U, 1)|` with
`α₄ = (1 + V^{-1/2})² / (1 - V^{-1/4})⁴`; in particular, for `0 < η ≤ 1/4` and every nonempty set
`Δ` of points with `Re s ≥ 1 - η`, such as the path `Δ` of the evaluation of `J(U)`,
`sup_{s ∈ Δ} |G(U, s)| / |G(U, 1)| ≤ α₄ ∏_{p ∈ P_U(d)} (1 - p^{-1/4})^{-2}` (Oesterlé's (3.5.4)).

Here `G_p = 1` means `G_p(s) = 1` for every `s`, and the supremum is the real supremum of the
ratios over `Δ`. The instance of `norm_partialEuler_le_of_three_quarters_le` at `P = P_U(d)`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.5, (3.5.4) (p. 318), with `P(d)` restricted
to the primes below `U`. -/
theorem norm_partialEuler_le_and_sSup_path_le {d : ℕ}
    (_hfund : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant
      (-(d : ℤ)))
    (_hd : 4 < d) {U : ℝ} (_hU : 1 < U) {V : ℝ}
    (_hVdef : V = ((d : ℝ) / 4) ^ (1 / (gaussClassNumber (-(d : ℤ)) : ℝ))) {P : Finset ℕ}
    (hPdef : P = (d.primeFactors.erase (d.primeFactors.sup id)).filter fun p : ℕ => (p : ℝ) < U)
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (hP : ∀ p ∈ P, α' p = 0 ∧ β' p = 0)
    (hrest : ∀ p : ℕ, p.Prime → (p : ℝ) < U → p ∉ P → V ≤ p ∨ ∀ s, eulerFactor α β α' β' p s = 1)
    (huniq : ∀ p q : ℕ, p.Prime → q.Prime → (p : ℝ) < U → (q : ℝ) < U → p ∉ P → q ∉ P →
      ¬ (∀ s, eulerFactor α β α' β' p s = 1) → ¬ (∀ s, eulerFactor α β α' β' q s = 1) → p = q)
    (hV : 1 < V) {η : ℝ} (_hη : 0 < η) (hη4 : η ≤ 1 / 4) {Δ : Set ℂ} (hΔ : Δ.Nonempty)
    (hΔre : ∀ s ∈ Δ, 1 - η ≤ s.re) :
    (∀ s : ℂ, 3 / 4 ≤ s.re → ‖partialEuler α β α' β' U s‖ ≤
      (1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4 *
        (∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹) * ‖partialEuler α β α' β' U 1‖) ∧
    sSup ((fun s => ‖partialEuler α β α' β' U s‖ / ‖partialEuler α β α' β' U 1‖) '' Δ) ≤
      (1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4 *
        ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹ := by
  have hshape : LocalShapeBelow α β α' β' P U V := by
    refine ⟨fun p hp => ?_, hrest, huniq⟩
    have hp' := hp
    rw [hPdef, Finset.mem_filter] at hp'
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp'.1), hp'.2, hP p hp⟩
  have hB : 0 ≤ (1 + V ^ (-(1 / 2 : ℝ))) ^ 2 / (1 - V ^ (-(1 / 4 : ℝ))) ^ 4 *
      ∏ p ∈ P, ((1 - (p : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2)⁻¹ :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  refine ⟨fun s hs => norm_partialEuler_le_of_three_quarters_le hC2 hV hshape hs, ?_⟩
  refine csSup_le (hΔ.image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  dsimp only
  rcases (norm_nonneg (partialEuler α β α' β' U 1)).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact hB
  · rw [div_le_iff₀ h0]
    exact norm_partialEuler_le_of_three_quarters_le hC2 hV hshape (by linarith [hΔre s hs])

end OesterleFundamentalIdentity
end MetaMathlibExt
