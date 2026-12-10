/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJOne
public import MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJTwo
public import MathlibExt.NumberTheory.LSeries.OesterlePropositionOneJThree

/-!
# Oesterlé's Proposition 1: the bounds for `J₁`, `J₂`, `J₃`

The three bounds of Oesterlé's Proposition 1 for his integrals `J₁`, `J₂`, `J₃` of (3.4.4)–(3.4.6),
for a finite set `R` of reduced forms of discriminant `-d` and `h = |R|`:
`MetaMathlibExt.oesterle_jOne_le`, `MetaMathlibExt.oesterle_jTwo_le` and
`MetaMathlibExt.oesterle_jThree_le`, stated together.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex
open scoped ComplexOrder

/-- **Oesterlé's Proposition 1.** Let `d > 0` be an integer, let `R` be a finite set of reduced
forms `(a, b, c)` of discriminant `-d` (`|b| ≤ a ≤ c`, `b² - 4ac = -d`) and `h = |R|`, let
`M, U > 0`, put `γ(s) = M^s Γ(s)²`, and let `σ > 1`. With Oesterlé's integrals `J₁`, `J₂`, `J₃` of
(3.4.4)–(3.4.6), written out in the statement:

a) `J₁ ≤ c₄ (h²/√U) (|log(dM/U)| + 3)⁴` with `c₄ = M/72`;

b) `J₂ ≤ c₅ h ∑_{q ∈ R} a(q)⁻¹` with `c₅ = 16π Γ(3/2)² ζ(2) M^{3/2} = (2π⁴/3) M^{3/2}`;

c) `J₃ ≤ c₆ h²/√d` with `c₆ = 4π² e M^{3/2} sup(2, log(4M))`.

Here `≤` is the order of `ComplexOrder`. Oesterlé prints `c₄ = M/96`; the quartic majorant used in
the proof of a) does not give `M/96` at `dM = U`, and gives `M/72`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 and its proof
(pp. 317–318), with `c₄` recomputed. -/
theorem oesterle_proposition_one (R : Finset (ℤ × ℤ × ℤ)) {d : ℤ} (hd : 0 < d)
    (hR : ∀ q ∈ R, 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧ q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -d)
    {M : ℝ} (hM : 0 < M) {U : ℝ} (hU : 0 < U) {σ : ℝ} (hσ : 1 < σ) :
    (R.card : ℂ) ^ 2 * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) ≤
        ((M / 72 * R.card ^ 2 / √U * (|Real.log (d * M / U)| + 3) ^ 4 : ℝ) : ℂ) ∧
      Real.pi * R.card * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ ((σ : ℂ) + t * I) * ((d : ℝ) : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
          (∑ q ∈ R, (q.1 : ℂ) ^ (-((σ : ℂ) + t * I))) * riemannZeta (2 * ((σ : ℂ) + t * I)) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ≤
        ((2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) * R.card * ∑ q ∈ R, ((q.1 : ℝ))⁻¹ : ℝ) : ℂ) ∧
      Real.pi ^ 2 / 4 * (R.card : ℂ) ^ 2 / (√(d : ℝ) : ℝ) * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ≤
        ((4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) * R.card ^ 2 /
          √(d : ℝ) : ℝ) : ℂ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact ⟨oesterle_jOne_le R.card hd' hM hU (σ := σ) (by linarith),
    oesterle_jTwo_le R (fun q hq => (hR q hq).1) hd' hM hσ,
    oesterle_jThree_le R.card hd' hM hσ⟩

/-- **Oesterlé's Proposition 1: bounds for `J₁`, `J₂`, `J₃`.** There is a constant `c₄` depending
only on `M` with the following property. let `-d` be a fundamental discriminant with `d > 4`,
`Q_d^{réd}` the finite set of Gauss-reduced
forms `q = (a, b, c)` with `b² - 4ac = -d`, `h = |Q_d^{réd}|` and `a(q) = a`, let `M > 0`,
`γ(s) = M^s Γ(s)²`, `U ≥ 1` and `σ > 1`. With
Oesterlé's integrals `J₁`, `J₂`, `J₃` of (3.4.4)–(3.4.6), written out in the statement:

a) `J₁ ≤ c₄ (h²/√U) (|log(dM/U)| + 3)⁴`;

b) `J₂ ≤ c₅ h ∑_{q ∈ Q_d^{réd}} a(q)⁻¹` with `c₅ = 16π Γ(3/2)² ζ(2) M^{3/2} = (2π⁴/3) M^{3/2}`;

c) `J₃ ≤ c₆ h²/√d` with `c₆ = 4π² e M^{3/2} sup(2, log(4M))`.

Here `≤` is the order of `ComplexOrder`. Oesterlé gives the value `c₄ = M/96` in a);
`oesterle_proposition_one` proves `c₄ = M/72`, which is the constant taken here.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.4, Proposition 1 (p. 317). -/
theorem exists_oesterle_proposition_one_of_reducedForms :
    ∃ c₄ : ℝ → ℝ, ∀ {d : ℤ},
        ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d) → 4 < d →
      ∀ {M : ℝ}, 0 < M → ∀ {U : ℝ}, 1 ≤ U → ∀ {σ : ℝ}, 1 < σ →
      ((reducedFormsOfDiscriminant (-d)).card : ℂ) ^ 2 * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        ((d : ℝ) : ℂ) ^ ((σ : ℂ) + t * I - 1 / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (U : ℂ) ^ (-((σ : ℂ) + t * I)) * ((σ : ℂ) + t * I) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 5)⁻¹) ≤
        ((c₄ M * (reducedFormsOfDiscriminant (-d)).card ^ 2 / √U * (|Real.log (d * M / U)| +
            3) ^ 4 : ℝ) : ℂ) ∧
      Real.pi * (reducedFormsOfDiscriminant (-d)).card * ((1 / (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ ((σ : ℂ) + t * I) * ((d : ℝ) : ℂ) ^ (((σ : ℂ) + t * I - 1) / 2) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) *
          (∑ q ∈ reducedFormsOfDiscriminant (-d), (q.1 : ℂ) ^ (-((σ : ℂ) + t * I))) *
              riemannZeta (2 * ((σ : ℂ) + t * I)) *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ≤
        ((2 * Real.pi ^ 4 / 3 * M ^ (3 / 2 : ℝ) * (reducedFormsOfDiscriminant (-d)).card *
            ∑ q ∈ reducedFormsOfDiscriminant (-d), ((q.1 : ℝ))⁻¹ : ℝ) : ℂ) ∧
      Real.pi ^ 2 / 4 * ((reducedFormsOfDiscriminant (-d)).card : ℂ) ^ 2 / (√(d : ℝ) : ℝ) * ((1 /
          (2 * Real.pi)) • ∫ t : ℝ,
        (2 : ℂ) ^ (2 * ((σ : ℂ) + t * I)) *
          ((M : ℂ) ^ ((σ : ℂ) + t * I + 1 / 2) * Gamma ((σ : ℂ) + t * I + 1 / 2) ^ 2) *
          (((σ : ℂ) + t * I) / ((σ : ℂ) + t * I - 1)) ^ 2 *
          (((σ : ℂ) + t * I - 1 / 2) ^ 3)⁻¹) ≤
        ((4 * Real.pi ^ 2 * Real.exp 1 * M ^ (3 / 2 : ℝ) * max 2 (Real.log (4 * M)) *
            (reducedFormsOfDiscriminant (-d)).card ^ 2 /
          √(d : ℝ) : ℝ) : ℂ) := by
  refine ⟨fun M => M / 72, fun {d} _ hd {M} hM {U} hU {σ} hσ => ?_⟩
  have hR : ∀ q ∈ reducedFormsOfDiscriminant (-d), 0 < q.1 ∧ |q.2.1| ≤ q.1 ∧ q.1 ≤ q.2.2 ∧
      q.2.1 ^ 2 - 4 * q.1 * q.2.2 = -d := by
    intro q hq
    obtain ⟨hr, hdisc⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
    obtain ⟨ha, -, hb, hac, -⟩ := hr
    exact ⟨ha, hb, hac, hdisc⟩
  exact oesterle_proposition_one _ (by omega) hR hM (by linarith) hσ

end MetaMathlibExt
