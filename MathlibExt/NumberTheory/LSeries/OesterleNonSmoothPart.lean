/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleEulerCoefficients
public import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# The non-smooth part of an Oesterlé Euler product

For an Oesterlé Euler product `G = ∑ g_n n^{-s} = ∏_p G_p` with (C2) and for `Re s > 3/2`,
`G(s) - G(U, s)` is the Dirichlet series of the coefficients at the non-`⌈U⌉`-smooth `n`
(`MetaMathlibExt.OesterleFundamentalIdentity.lSeries_sub_partialEuler_eq_lSeries_nonSmooth`).
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex PowerSeries

-- The restriction of `F` to the `N`-smooth numbers.
noncomputable def smoothPart (N : ℕ) (F : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ N.smoothNumbers then F n else 0

-- Cutting local data at the primes `≥ N` restricts `ofPrimePowerValues` to the `N`-smooth numbers.
lemma ofPrimePowerValues_eq_smoothPart {e e' : ℕ → ℕ → ℂ} {N : ℕ}
    (h1 : ∀ q < N, ∀ k, e' q k = e q k) (h2 : ∀ q, N ≤ q → ∀ k, 1 ≤ k → e' q k = 0) :
    ⇑(ArithmeticFunction.ofPrimePowerValues e') =
      smoothPart N (ArithmeticFunction.ofPrimePowerValues e) := by
  funext n
  simp only [smoothPart]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [ArithmeticFunction.ofPrimePowerValues_apply_of_ne_zero e' hn]
  by_cases hs : n ∈ N.smoothNumbers
  · simp only [hs, ↓reduceIte]
    rw [ArithmeticFunction.ofPrimePowerValues_apply_of_ne_zero e hn]
    refine Finsupp.prod_congr fun q hq => h1 q ?_ _
    rw [Nat.support_factorization] at hq
    exact (Nat.mem_smoothNumbers.1 hs).2 q (Nat.mem_primeFactors_iff_mem_primeFactorsList.1 hq)
  · simp only [hs, ↓reduceIte]
    rw [Nat.mem_smoothNumbers, not_and, not_forall] at hs
    obtain ⟨q, hq⟩ := hs hn
    rw [not_imp, not_lt] at hq
    obtain ⟨hqm, hNq⟩ := hq
    have hqs : q ∈ n.factorization.support := by
      rw [Nat.support_factorization]; exact Nat.mem_primeFactors_iff_mem_primeFactorsList.2 hqm
    rw [Finsupp.prod]
    exact Finset.prod_eq_zero hqs
      (h2 q hNq _ (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hqs)))

-- The restriction to the `N`-smooth numbers commutes with Dirichlet convolution.
lemma smoothPart_convolution (N : ℕ) (F G : ℕ → ℂ) :
    smoothPart N (LSeries.convolution F G) =
      LSeries.convolution (smoothPart N F) (smoothPart N G) := by
  funext n
  simp only [smoothPart, LSeries.convolution_def]
  by_cases hs : n ∈ N.smoothNumbers
  · simp only [hs, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hxn, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    have h1 : x.1 ∈ N.smoothNumbers := Nat.mem_smoothNumbers_of_dvd hs ⟨x.2, hxn.symm⟩
    have h2 : x.2 ∈ N.smoothNumbers :=
      Nat.mem_smoothNumbers_of_dvd hs ⟨x.1, by rw [mul_comm]; exact hxn.symm⟩
    simp only [h1, h2, ↓reduceIte]
  · simp only [hs, ↓reduceIte]
    refine (Finset.sum_eq_zero fun x hx => ?_).symm
    obtain ⟨hxn, -⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    by_cases h1 : x.1 ∈ N.smoothNumbers
    · by_cases h2 : x.2 ∈ N.smoothNumbers
      · exact absurd (hxn ▸ Nat.mul_mem_smoothNumbers h1 h2) hs
      · simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- **The non-smooth part of an Oesterlé Euler product.** Let `G(s) = ∑ g_n n^{-s}` (`LSeries g`)
be absolutely convergent for `Re s > 3/2` and equal there to the Euler product of Oesterlé's
factors `G_p = eulerFactor α β α' β' p`, with `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` (condition (C2)).
Then for every real `U` and `Re s > 3/2`, `G(s) - G(U, s)` is the Dirichlet series of the
coefficients `g_n` at the `n` that are not `⌈U⌉`-smooth (Oesterlé's `G(U*, s)`):
`G(U, s) = ∏_{p < U} G_p(s)` is the Dirichlet series of the `⌈U⌉`-smooth coefficients.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.1, `G(U, s)` and `G(U*, s)` (p. 314). -/
theorem lSeries_sub_partialEuler_eq_lSeries_nonSmooth {g α β α' β' : ℕ → ℂ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeries g s - partialEuler α β α' β' U s =
      LSeries (fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) s := by
  classical
  set N := ⌈U⌉₊ with hNdef
  set cut : (ℕ → ℂ) → ℕ → ℂ := fun a q => if q < N then a q else 0 with hcutdef
  -- the cut parameters satisfy (C2)
  have hC2c : ∀ p : ℕ, p.Prime → ‖cut α p‖ ≤ √p ∧ ‖cut β p‖ ≤ √p ∧ ‖cut α' p‖ ≤ √p ∧
      ‖cut β' p‖ ≤ √p := by
    intro p hp
    by_cases h : p < N
    · simpa [cut, h] using hC2 p hp
    · simp [cut, h]
  -- the convolution of the cut local data is the smooth part of the convolution
  have hlin : ∀ a : ℕ → ℂ, ⇑(ArithmeticFunction.ofPrimePowerValues (linLocal (cut a))) =
      smoothPart N (ArithmeticFunction.ofPrimePowerValues (linLocal a)) :=
    fun a => ofPrimePowerValues_eq_smoothPart (fun q hq k => by simp [linLocal, cut, hq])
      (fun q hq k hk => by
        simp only [linLocal, cut, not_lt.2 hq, ↓reduceIte, map_zero, zero_mul, add_zero,
          coeff_one]
        simp [show k ≠ 0 by omega])
  have hgeom : ∀ a : ℕ → ℂ, ⇑(ArithmeticFunction.ofPrimePowerValues (geomLocal (cut a))) =
      smoothPart N (ArithmeticFunction.ofPrimePowerValues (geomLocal a)) :=
    fun a => ofPrimePowerValues_eq_smoothPart (fun q hq k => by simp [geomLocal, cut, hq])
      (fun q hq k hk => by
        simp only [geomLocal, cut, not_lt.2 hq, ↓reduceIte, neg_zero]
        exact zero_pow (by omega))
  have hconv : eulerConvolution (cut α) (cut β) (cut α') (cut β') =
      smoothPart N (eulerConvolution α β α' β') := by
    simp only [eulerConvolution, hlin, hgeom, smoothPart_convolution]
  -- its Dirichlet series is the partial Euler product
  obtain ⟨hsum, hprodc⟩ := hasProd_eulerFactor_convolution hC2c hs
  set S : Finset Nat.Primes := (Finset.range N).subtype Nat.Prime with hSdef
  have hP : HasProd (fun p : Nat.Primes => eulerFactor (cut α) (cut β) (cut α') (cut β') p s)
      (∏ p ∈ S, eulerFactor α β α' β' p s) := by
    have hone : ∀ p ∉ S, eulerFactor (cut α) (cut β) (cut α') (cut β') p s = 1 := by
      intro p hp
      have hpN : ¬ (p : ℕ) < N := fun h =>
        hp (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      simp [eulerFactor, cut, hpN]
    convert hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _) hone using 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpN : (p : ℕ) < N := Finset.mem_range.1 (Finset.mem_subtype.1 hp)
    simp [eulerFactor, cut, hpN]
  have hpart : partialEuler α β α' β' U s =
      LSeries (eulerConvolution (cut α) (cut β) (cut α') (cut β')) s := by
    rw [hprodc.unique hP, hSdef]
    unfold partialEuler
    rw [← Finset.prod_subtype_eq_prod_filter]
    rfl
  -- the smooth part of `g`
  have hgS : ∀ {n : ℕ}, n ≠ 0 →
      smoothPart N g n = eulerConvolution (cut α) (cut β) (cut α') (cut β') n := by
    intro n hn
    rw [hconv]
    simp only [smoothPart]
    split_ifs
    · exact eq_convolution_of_hasProd hg hprod hC2 hn
    · rfl
  have hsumS : LSeriesSummable (smoothPart N g) s :=
    hsum.congr' s (Filter.eventually_atTop.2 ⟨1, fun n hn => (hgS (by omega)).symm⟩)
  have hnon : (fun n => if n ∈ N.smoothNumbers then 0 else g n) = g - smoothPart N g := by
    funext n
    simp only [smoothPart, Pi.sub_apply]
    split_ifs <;> simp
  rw [hnon, LSeries_sub (hg s hs) hsumS, LSeries_congr hgS s, hpart]

end OesterleFundamentalIdentity
end MetaMathlibExt
