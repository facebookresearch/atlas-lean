/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.EpsteinZeta
public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Epstein

/-!
# Continuation of the Eisenstein series of `Γ₀(N)` at the cusp `∞`

For `N ≥ 1` and `z` in the upper half-plane, `ζ_N(2s) E_N(z, s)` extends to a meromorphic
function `F` of `s` whose only pole is a simple pole at `s = 1` of residue `π φ(N) / (2N²)`; for
`s` not a nonpositive integer, `2 π^{-s} Γ(s) F(s) = N^{-s} ∑_{d ∣ N} μ(d) d^{-s} Λ(Nz/d, s)`; and
for every `s`, `Λ(w, s) = Λ(w, 1 - s)`
(`MetaMathlibExt.exists_eisensteinSeriesGamma0_continuation`).
-/

@[expose] public section

open Complex Filter Topology
open scoped Real

namespace MetaMathlibExt

noncomputable section

-- The Epstein zeta function `Z_w`, extended by `0` off the upper half-plane.
def epsteinZeta' (w s : ℂ) : ℂ := if h : 0 < w.im then epsteinZeta w h s else 0

-- The completed Epstein zeta function `Λ_w`, extended by `0` off the upper half-plane.
def completedEpsteinZeta' (w s : ℂ) : ℂ :=
  if h : 0 < w.im then completedEpsteinZeta w h s else 0

lemma epsteinZeta'_of_pos {w : ℂ} (hw : 0 < w.im) (s : ℂ) :
    epsteinZeta' w s = epsteinZeta w hw s := by
  unfold epsteinZeta'
  split_ifs
  rfl

lemma im_mul_div_pos {N δ : ℕ} (hN : 0 < N) (hδ : 0 < δ) {z : ℂ} (hz : 0 < z.im) :
    0 < ((N : ℂ) * z / δ).im := by
  rw [Complex.div_natCast_im]
  simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
  positivity

-- `∑_{d ∣ N} μ(d) / d = φ(N) / N`.
lemma sum_moebius_div {N : ℕ} (hN : 0 < N) :
    ∑ δ ∈ N.divisors, (ArithmeticFunction.moebius δ : ℂ) * (δ : ℂ)⁻¹ = Nat.totient N / N := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun n => (Nat.totient n : ℂ)) (g := fun n => (n : ℂ))).1
    (fun n _ => by exact_mod_cast Nat.sum_totient n) N hN
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (ArithmeticFunction.moebius a : ℂ) * (b : ℂ))]
    at h
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hδN : δ ∣ N := Nat.dvd_of_mem_divisors hδ
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hδ).ne'
  rw [Nat.cast_div hδN hδ0]
  field_simp

-- On `Re s > 1`, the Epstein series `epsteinSeries` is the Epstein zeta function.
lemma epsteinSeries_eq_epsteinZeta {w : ℂ} (hw : 0 < w.im) {s : ℂ} (hs : 1 < s.re) :
    epsteinSeries w s = epsteinZeta w hw s := by
  rw [epsteinSeries, ← (hasSum_epsteinZeta hw hs).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [epsteinTerm_eq]
  rfl

-- The continuation of `ζ_N(2s) E_N(z, s)`:
-- `½ N^{-s} ∑_{d ∣ N} μ(d) d^{-s} Z(Nz/d, s)`.
def eisensteinSeriesGamma0Cont (N : ℕ) (z s : ℂ) : ℂ :=
  1 / 2 * (N : ℂ) ^ (-s) * ∑ δ ∈ N.divisors,
    (ArithmeticFunction.moebius δ : ℂ) * (δ : ℂ) ^ (-s) * epsteinZeta' ((N : ℂ) * z / δ) s

lemma eisensteinSeriesGamma0Cont_eq {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) {s : ℂ}
    (hs : 1 < s.re) :
    eisensteinSeriesGamma0Cont N z s =
      LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) * eisensteinSeriesGamma0 N z s := by
  have h := two_mul_LSeries_one_mul_eisensteinSeriesGamma0 hN hz hs
  rw [eisensteinSeriesGamma0Cont]
  have hsum : ∑ δ ∈ N.divisors, (ArithmeticFunction.moebius δ : ℂ) * (δ : ℂ) ^ (-s) *
      epsteinZeta' ((N : ℂ) * z / δ) s = ∑ δ ∈ N.divisors,
      (ArithmeticFunction.moebius δ : ℂ) * (δ : ℂ) ^ (-s) * epsteinSeries ((N : ℂ) * z / δ) s := by
    refine Finset.sum_congr rfl fun δ hδ => ?_
    have hw := im_mul_div_pos hN (Nat.pos_of_mem_divisors hδ) hz
    rw [epsteinZeta'_of_pos hw, epsteinSeries_eq_epsteinZeta hw hs]
  rw [hsum, mul_assoc, ← h]
  ring

lemma differentiableAt_epsteinZeta' {w : ℂ} (hw : 0 < w.im) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (epsteinZeta' w) s := by
  have : epsteinZeta' w = epsteinZeta w hw := funext fun s => epsteinZeta'_of_pos hw s
  rw [this]
  exact differentiableAt_epsteinZeta hw hs

lemma differentiableAt_nat_cpow_neg (n : ℕ) (hn : 0 < n) (s : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ => (n : ℂ) ^ (-s)) s :=
  (differentiableAt_id.neg).const_cpow (Or.inl (by exact_mod_cast hn.ne'))

lemma analyticAt_eisensteinSeriesGamma0Cont {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im)
    {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ (eisensteinSeriesGamma0Cont N z) s := by
  refine DifferentiableOn.analyticAt (s := {1}ᶜ) (fun w hw => ?_)
    (isOpen_compl_singleton.mem_nhds hs)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold eisensteinSeriesGamma0Cont
  refine ((differentiableAt_nat_cpow_neg N hN w).const_mul _).mul ?_
  refine DifferentiableAt.fun_sum fun δ hδ => ?_
  have hδ0 := Nat.pos_of_mem_divisors hδ
  exact ((differentiableAt_nat_cpow_neg δ hδ0 w).const_mul _).mul
    (differentiableAt_epsteinZeta' (im_mul_div_pos hN hδ0 hz) hw)

lemma tendsto_sub_one_mul_eisensteinSeriesGamma0Cont {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : 0 < z.im) :
    Tendsto (fun s => (s - 1) * eisensteinSeriesGamma0Cont N z s) (𝓝[≠] 1)
      (𝓝 (π * Nat.totient N / (2 * N ^ 2))) := by
  have hc : ∀ n : ℕ, 0 < n → Tendsto (fun s : ℂ => (n : ℂ) ^ (-s)) (𝓝[≠] 1)
      (𝓝 ((n : ℂ)⁻¹)) := fun n hn => by
    have := ((differentiableAt_nat_cpow_neg n hn 1).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {1}ᶜ))
    simpa [Complex.cpow_neg_one] using this
  have hterm : ∀ δ ∈ N.divisors, Tendsto (fun s => (ArithmeticFunction.moebius δ : ℂ) *
      (δ : ℂ) ^ (-s) * ((s - 1) * epsteinZeta' ((N : ℂ) * z / δ) s)) (𝓝[≠] 1)
      (𝓝 ((ArithmeticFunction.moebius δ : ℂ) * (δ : ℂ)⁻¹ * π)) := by
    intro δ hδ
    have hδ0 := Nat.pos_of_mem_divisors hδ
    have hw := im_mul_div_pos hN hδ0 hz
    simp_rw [epsteinZeta'_of_pos hw]
    exact (tendsto_const_nhds.mul (hc δ hδ0)).mul (tendsto_sub_one_mul_epsteinZeta hw)
  have hsum := tendsto_finsetSum N.divisors hterm
  have hfin := (tendsto_const_nhds (x := (1 / 2 : ℂ))).mul ((hc N hN).mul hsum)
  have heq : (fun s => (s - 1) * eisensteinSeriesGamma0Cont N z s) = fun s => 1 / 2 *
      ((N : ℂ) ^ (-s) * ∑ δ ∈ N.divisors, (ArithmeticFunction.moebius δ : ℂ) * (δ : ℂ) ^ (-s) *
        ((s - 1) * epsteinZeta' ((N : ℂ) * z / δ) s)) := funext fun s => by
    simp only [eisensteinSeriesGamma0Cont, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    ring
  rw [heq]
  convert hfin using 2
  rw [← Finset.sum_mul, sum_moebius_div hN]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

lemma completedEpsteinZeta'_of_pos {w : ℂ} (hw : 0 < w.im) (s : ℂ) :
    completedEpsteinZeta' w s = completedEpsteinZeta w hw s := by
  unfold completedEpsteinZeta'
  split_ifs
  rfl

-- Ogg's identity for the continuation, for `s` not a nonpositive integer:
-- `2 π^{-s} Γ(s) F(s) = N^{-s} ∑_{d ∣ N} μ(d) d^{-s} Λ(Nz/d, s)`.
lemma two_mul_cpow_mul_Gamma_mul_eisensteinSeriesGamma0Cont {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : 0 < z.im) {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    2 * Complex.cpow (π : ℂ) (-s) * Complex.Gamma s * eisensteinSeriesGamma0Cont N z s =
      (N : ℂ) ^ (-s) * ∑ δ ∈ N.divisors, (ArithmeticFunction.moebius δ : ℂ) * (δ : ℂ) ^ (-s) *
        completedEpsteinZeta' ((N : ℂ) * z / δ) s := by
  rw [eisensteinSeriesGamma0Cont, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  have hw := im_mul_div_pos hN (Nat.pos_of_mem_divisors hδ) hz
  rw [epsteinZeta'_of_pos hw, completedEpsteinZeta'_of_pos hw, completedEpsteinZeta_eq_mul hw hs]
  ring

/-- **Continuation of the Eisenstein series of `Γ₀(N)` at the cusp `∞`.** Let `N ≥ 1`, let `z` be
in the upper half-plane, let `E_N(z, s)` be the Eisenstein series of `Γ₀(N)` at `∞`
(`eisensteinSeriesGamma0 N z s`) and `ζ_N(s) = ∑_{(n, N) = 1} n^{-s}`, the `L`-series of the
principal character modulo `N`, and let `Λ(w, s)` be the completed Epstein zeta function of `Q_w`
(`completedEpsteinZeta`, extended by `0` off the upper half-plane as `completedEpsteinZeta'`),
equal to `π^{-s} Γ(s) Z(w, s)` for `s` away from the poles `0, -1, -2, …` of `Γ`. Then
`ζ_N(2s) E_N(z, s)` extends to a function `F` of `s ∈ ℂ` that is analytic except at `s = 1`,
where it has a simple pole of residue `π φ(N) / (2N²)`, with `φ` Euler's function; away from the
poles `0, -1, -2, …` of `Γ`,
$$2\, \pi^{-s}\, \Gamma(s)\, F(s) = N^{-s} \sum_{d \mid N} \mu(d)\, d^{-s}\, \Lambda(Nz/d, s);$$
and for every `s`, `Λ(w, s) = Λ(w, 1 - s)`.

`F(s) = ½ N^{-s} ∑_{d ∣ N} μ(d) d^{-s} Z(Nz/d, s)`, which on `Re s > 1` is `ζ_N(2s) E_N(z, s)` by
Ogg's identity (`two_mul_LSeries_one_mul_eisensteinSeriesGamma0`). Each `Z(w, ·)` is analytic
away from `1` with residue `π` there, and `∑_{d ∣ N} μ(d)/d = φ(N)/N` gives the residue.

Source: A. P. Ogg, *On a convolution of L-series*, Invent. Math. 7 (1969), 297–312, §2, pp. 303–304;
the proof here is worked out from the Epstein zeta function's continuation. -/
theorem exists_eisensteinSeriesGamma0_continuation {N : ℕ} (hN : 0 < N) {z : ℂ}
    (hz : 0 < z.im) :
    ∃ F : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re → F s =
        LSeries (fun n => (1 : DirichletCharacter ℂ N) n) (2 * s) * eisensteinSeriesGamma0 N z s) ∧
      (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ F s) ∧
      Tendsto (fun s => (s - 1) * F s) (𝓝[≠] 1) (𝓝 (π * Nat.totient N / (2 * N ^ 2))) ∧
      (∀ s : ℂ, (∀ n : ℕ, s ≠ -(n : ℂ)) →
        2 * Complex.cpow (π : ℂ) (-s) * Complex.Gamma s * F s =
          (N : ℂ) ^ (-s) * ∑ δ ∈ N.divisors, (ArithmeticFunction.moebius δ : ℂ) *
            (δ : ℂ) ^ (-s) * completedEpsteinZeta' ((N : ℂ) * z / δ) s) ∧
      ∀ w : ℂ, ∀ s : ℂ, completedEpsteinZeta' w (1 - s) = completedEpsteinZeta' w s :=
  ⟨eisensteinSeriesGamma0Cont N z, fun _ hs => eisensteinSeriesGamma0Cont_eq hN hz hs,
    fun _ hs => analyticAt_eisensteinSeriesGamma0Cont hN hz hs,
    tendsto_sub_one_mul_eisensteinSeriesGamma0Cont hN hz,
    fun _ hs => two_mul_cpow_mul_Gamma_mul_eisensteinSeriesGamma0Cont hN hz hs,
    fun w s => by
      unfold completedEpsteinZeta'
      split_ifs with hw
      · exact completedEpsteinZeta_one_sub w hw s
      · rfl⟩

end

end MetaMathlibExt
