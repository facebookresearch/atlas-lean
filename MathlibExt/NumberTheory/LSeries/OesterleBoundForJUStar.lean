/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleJUStarThreeIntegrals
public import MathlibExt.NumberTheory.LSeries.OesterlePropositionOne
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormsFundamentalCard

/-!
# Oesterlé's bound for `J(U*)`

For `d > 0`, the set `Q_d^{réd}` of Gauss-reduced forms of discriminant `-d` with `h` elements, and
`Ψ`, `G` satisfying Oesterlé's condition (C1) in reduced-form form, `|J(U*)|` is at most
`c₄ (h²/√U)(|log(dM/U)| + 3)⁴ + c₅ h ∑_q a(q)⁻¹ + c₆ h²/√d` for `U ≥ 1` and `σ > 1`.

## Proof

Oesterlé's (3.4.3) (`MetaMathlibExt.norm_oesterleIntegral_le_threeIntegrals`) bounds `|J(U*)|` by
`J₁ + J₂ + J₃`, and Proposition 1 (`MetaMathlibExt.oesterle_proposition_one`) bounds each.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex OesterleFundamentalIdentity BinaryQuadraticForm
open scoped LSeries.notation ComplexOrder

/-- **Oesterlé's bound for `J(U*)`.** Let `d > 0`, let `Q_d^{réd}` be the finite set of
Gauss-reduced forms `q = (a, b, c)` with `b² - 4ac = -d` (`reducedFormsOfDiscriminant (-d)`), with
`h` elements, and `a(q) = a`. Let `M > 0`, `γ(s) = M^s Γ(s)²`, and let `Ψ = ∑ ψ_n n^{-s}`,
`G = ∑ g_n n^{-s}` satisfy Oesterlé's condition (C1) in the form `|ψ_n n^{-1/2}| ≤ z_n` and
`|g_n n^{-1/2}| ≤ ∑_{kl = n} b_k b_l`, as in
`MetaMathlibExt.norm_oesterleIntegral_le_threeIntegrals`.
For `U ≥ 1` let `J(U*)` be the integral of Oesterlé's fundamental identity with `G(U*, s)`, on
`Re s = σ + 1/2`. Then for every `σ > 1`
$$|J(U^*)| \le c_4 \frac{h^2}{\sqrt U}\Bigl(\Bigl|\log\frac{dM}{U}\Bigr| + 3\Bigr)^4 +
  c_5 h \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-1} + c_6 \frac{h^2}{\sqrt d},$$
with `c₄ = M/72`, `c₅ = (2π⁴/3) M^{3/2}` and `c₆ = 4π² e M^{3/2} sup(2, log(4M))`. Oesterlé prints
`c₄ = M/96`. When `-d` is a fundamental discriminant, `h` is the Gauss class number `h(-d)`
(`MetaMathlibExt.card_reducedFormsOfDiscriminant_of_isFundamental`).

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, condition (C1) (p. 314), and §3.4, (3.4.3) and
Proposition 1 (pp. 316–318), with `c₄` recomputed. -/
theorem norm_oesterleIntegral_le_bound {d : ℤ} (hd : 0 < d) {M : ℝ} (hM : 0 < M) {U : ℝ}
    (hU : 1 ≤ U) {σ : ℝ} (hσ : 1 < σ) (ψ g : ℕ → ℂ)
    (hψ : ∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n)
    (hg : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
      (reducedFormsCoeffs (reducedFormsOfDiscriminant (-d)) ⍟
        reducedFormsCoeffs (reducedFormsOfDiscriminant (-d))) n) :
    ‖oesterleIntegral (d : ℝ) M ψ
        (L fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) (σ + 1 / 2)‖ ≤
      M / 72 * (reducedFormsOfDiscriminant (-d)).card ^ 2 / √U *
          (|Real.log (d * M / U)| + 3) ^ 4 +
        2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) * (reducedFormsOfDiscriminant (-d)).card *
          ∑ q ∈ reducedFormsOfDiscriminant (-d), ((q.1 : ℝ))⁻¹ +
        4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) *
          (reducedFormsOfDiscriminant (-d)).card ^ 2 / √(d : ℝ) := by
  set R := reducedFormsOfDiscriminant (-d) with hRdef
  have hR : ∀ q ∈ R, 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
      q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -d := by
    intro q hq
    obtain ⟨hr, hdisc⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
    obtain ⟨ha, -, hb, hac, -⟩ := hr
    exact ⟨ha, hb, hac, hdisc⟩
  have h3 := norm_oesterleIntegral_le_threeIntegrals R hd hR hM hU hσ ψ g hψ hg
  obtain ⟨ha, hb, hc⟩ := oesterle_proposition_one R hd hR hM (U := U) (by linarith) (σ := σ) hσ
  have hsum := (h3.trans (add_le_add (add_le_add ha hb) hc))
  rw [← ofReal_add, ← ofReal_add, Complex.real_le_real] at hsum
  exact hsum

/-- **Oesterlé's bound for `J(U*)`.** There is a constant `c₄` depending only on `M` with the
following property. let `-d` be a fundamental discriminant with `d > 4`, `Q_d^{réd}` the finite set
of Gauss-reduced
forms `q = (a, b, c)` with `b² - 4ac = -d`, `h = |Q_d^{réd}|` and `a(q) = a`, let `M > 0`,
`γ(s) = M^s Γ(s)²`, and let `Ψ = ∑ ψ_n n^{-s}` and `G = ∑ g_n n^{-s}`
satisfy Oesterlé's condition (C1) in the form `|ψ_n n^{-1/2}| ≤ z_n` and
`|g_n n^{-1/2}| ≤ ∑_{kl = n} b_k b_l` for `n ≥ 1`, with `z_n` the coefficients of `ζ(2s)²` and `b_n`
those of `B(s) = ∑_{q ∈ Q_d^{réd}} (a(q)^{-s} + ∑_{(m, n) ∈ ℤ × ℤ_{≥1}, gcd(m, n) = 1} q(m,
n)^{-s})`.
For `U ≥ 1` let `J(U*)` be the integral of Oesterlé's fundamental identity with `G(U*, s)`, the
series of the `g_n` over the `n` that are not `⌈U⌉`-smooth, on `Re s = σ + 1/2`. Then for every
`U ≥ 1` and every `σ > 1`
$$|J(U^*)| \le c_4 \frac{h^2}{\sqrt U}\Bigl(\Bigl|\log \frac{dM}{U}\Bigr| + 3\Bigr)^4 +
  c_5 h \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-1} + c_6 \frac{h^2}{\sqrt d},$$
with `c₅ = (2π⁴/3) M^{3/2}` and `c₆ = 4π² e M^{3/2} sup(2, log(4M))`. Oesterlé's Proposition 1 gives
the value `c₄ = M/96`; `norm_oesterleIntegral_le_bound` proves `c₄ = M/72`, which is the constant
taken here.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, condition (C1) (p. 314), and §3.4, (3.4.3) and
Proposition 1 (pp. 316–318). -/
theorem exists_norm_oesterleIntegral_le_bound_of_fundamental :
    ∃ c₄ : ℝ → ℝ, ∀ {d : ℤ},
        ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d) → 4 < d →
      ∀ {M : ℝ}, 0 < M → ∀ {U : ℝ}, 1 ≤ U → ∀ {σ : ℝ}, 1 < σ → ∀ ψ g : ℕ → ℂ,
      (∀ n ≠ 0, ‖ψ n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ zetaTwoSqCoeffs n) →
      (∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤
        (reducedFormsCoeffs (reducedFormsOfDiscriminant (-d)) ⍟
          reducedFormsCoeffs (reducedFormsOfDiscriminant (-d))) n) →
      ‖oesterleIntegral (d : ℝ) M ψ
        (L fun n => if n ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else g n) (σ + 1 / 2)‖ ≤
      c₄ M * (reducedFormsOfDiscriminant (-d)).card ^ 2 / √U *
          (|Real.log (d * M / U)| + 3) ^ 4 +
        2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) * (reducedFormsOfDiscriminant (-d)).card *
          ∑ q ∈ reducedFormsOfDiscriminant (-d), ((q.1 : ℝ))⁻¹ +
        4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) *
          (reducedFormsOfDiscriminant (-d)).card ^ 2 / √(d : ℝ) :=
  ⟨fun M => M / 72, fun {d} _ hd {_} hM {_} hU {_} hσ ψ g hψ hg =>
    norm_oesterleIntegral_le_bound (d := d) (by omega) hM hU hσ ψ g hψ hg⟩

end MetaMathlibExt
