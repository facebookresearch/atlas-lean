/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity
public import MathlibExt.NumberTheory.ModularForms.CuspFormRapidDecay

/-!
# Goldfeld's condition (C3) for a product of two completed `L`-functions

Oesterlé's condition (C3) asks that `F(s) = d^s γ(s) Ψ(s) G(s)` extend to an entire function of
rapid decay in vertical strips, invariant under `s ↦ 2 - s`, with a zero of order at least three
at `s = 1`. For a weight-two newform `f` and its quadratic twist `f ⊗ χ`, `F` is the product
`Λ(f, s) Λ(f ⊗ χ, s)` of two completed `L`-functions, and (C3) follows from their analytic
properties. This file proves that step.

* `MetaMathlibExt.OesterleFundamentalIdentity.RapidDecayInStrips.mul`: rapid decay in vertical
  strips is preserved by products.
* `MetaMathlibExt.goldfeld_conditionC3_of_mul`: if `Λ₁` and `Λ₂` are entire, of rapid decay in
  vertical strips, with `Λᵢ(2 - s) = εᵢ Λᵢ(s)` and `ε₁ ε₂ = 1`, and `Λ₁(s) = (s - 1)³ H(s)` with
  `H` entire, then `Λ₁ Λ₂` satisfies the four (C3) hypotheses `_hFd`, `hFdec`, `hsymm` and
  `hzero` of `MetaMathlibExt.OesterleFundamentalIdentity.oesterle_fundamental_identity`.
* `CuspForm.goldfeld_conditionC3_completedLFunction_mul`: the same for `Λ(f, s) Λ(g, s)`, where
  `f` and `g` are weight-two cusp forms on `Γ₀(N)` and `Γ₀(Q)` with Fricke eigenvalues `ε_f`, `ε_g`
  (`f ∣[2] W_N = ε_f f`, `g ∣[2] W_Q = ε_g g`) and `ε_f ε_g = 1`.

The sign convention is that of the Fricke eigenvalue: `f ∣[2] W_N = ε_f f` gives
`Λ(f, 2 - s) = -ε_f Λ(f, s)` (`CuspForm.completedLFunction_two_sub`). Oesterlé writes
`f(-1/(Nτ)) = -ε N τ² f(τ)`, so his sign `ε` is `-ε_f`, and the product of the two signs is the
same in both conventions. In Oesterlé's application `g = f ⊗ χ`, whose sign is
`χ(-N) ε(f) = ε(f)` (§2.2), so that the product of the signs is `ε(f)² = 1`; the twist itself is
not stated here.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323: §2.1 and §2.2 (p. 313), condition (C3) of §3
(p. 314), and §4.1, Proposition 2 and its proof (p. 319).
-/

@[expose] public section

set_option autoImplicit false

open Complex CongruenceSubgroup

namespace MetaMathlibExt

namespace OesterleFundamentalIdentity

/-- **Rapid decay in strips is preserved by products.** If `F` and `G` are of rapid decay at
infinity in the vertical strips `σ₁ ≤ Re s ≤ σ₂` with `[σ₁, σ₂] ⊆ S`, so is `s ↦ F(s) G(s)`: in
such a strip `‖F(σ + it)‖ |t|^k` is bounded and `‖G(σ + it)‖` is bounded for `|t|` large. -/
theorem RapidDecayInStrips.mul {F G : ℂ → ℂ} {S : Set ℝ} (hF : RapidDecayInStrips F S)
    (hG : RapidDecayInStrips G S) : RapidDecayInStrips (fun s => F s * G s) S := by
  intro k σ₁ σ₂ hI
  obtain ⟨C₁, T₁, h₁⟩ := hF k σ₁ σ₂ hI
  obtain ⟨C₂, T₂, h₂⟩ := hG 0 σ₁ σ₂ hI
  refine ⟨C₁ * max C₂ 0, max T₁ T₂, fun σ hσ t ht => ?_⟩
  have hF' := h₁ σ hσ t ((le_max_left _ _).trans ht)
  have hG' : ‖G (σ + t * I)‖ ≤ max C₂ 0 := by
    have h := h₂ σ hσ t ((le_max_right _ _).trans ht)
    rw [pow_zero, mul_one] at h
    exact h.trans (le_max_left _ _)
  have hC₁ : 0 ≤ C₁ := (mul_nonneg (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)).trans hF'
  rw [norm_mul]
  calc ‖F (σ + t * I)‖ * ‖G (σ + t * I)‖ * |t| ^ k
      = ‖F (σ + t * I)‖ * |t| ^ k * ‖G (σ + t * I)‖ := by ring
    _ ≤ C₁ * max C₂ 0 := mul_le_mul hF' hG' (norm_nonneg _) hC₁

end OesterleFundamentalIdentity

open OesterleFundamentalIdentity

/-- **Goldfeld's condition (C3) for a product of two completed `L`-functions.** Let `Λ₁` and
`Λ₂` be entire functions of rapid decay at infinity in every vertical strip, with functional
equations `Λ₁(2 - s) = ε₁ Λ₁(s)` and `Λ₂(2 - s) = ε₂ Λ₂(s)` whose signs satisfy `ε₁ ε₂ = 1`, and
suppose that `Λ₁(s) = (s - 1)³ H(s)` with `H` entire. Then `F(s) = Λ₁(s) Λ₂(s)` is entire, of
rapid decay in every vertical strip, satisfies `F(2 - s) = F(s)`, and `F(s) = (s - 1)³ F₁(s)` with
`F₁` entire. These are the (C3) hypotheses `_hFd`, `hFdec`, `hsymm` and `hzero` of
`MetaMathlibExt.OesterleFundamentalIdentity.oesterle_fundamental_identity`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, condition (C3) of §3 (p. 314) and §4.1, the proof
of Proposition 2 (p. 319). -/
theorem goldfeld_conditionC3_of_mul (Λ₁ Λ₂ H : ℂ → ℂ) (ε₁ ε₂ : ℂ)
    (h₁ : Differentiable ℂ Λ₁) (h₂ : Differentiable ℂ Λ₂)
    (hd₁ : RapidDecayInStrips Λ₁ Set.univ) (hd₂ : RapidDecayInStrips Λ₂ Set.univ)
    (hfe₁ : ∀ s, Λ₁ (2 - s) = ε₁ * Λ₁ s) (hfe₂ : ∀ s, Λ₂ (2 - s) = ε₂ * Λ₂ s)
    (hε : ε₁ * ε₂ = 1) (hH : Differentiable ℂ H) (hz : ∀ s, Λ₁ s = (s - 1) ^ 3 * H s) :
    Differentiable ℂ (fun s => Λ₁ s * Λ₂ s) ∧
      RapidDecayInStrips (fun s => Λ₁ s * Λ₂ s) Set.univ ∧
      (∀ s, Λ₁ (2 - s) * Λ₂ (2 - s) = Λ₁ s * Λ₂ s) ∧
      ∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧ ∀ s, Λ₁ s * Λ₂ s = (s - 1) ^ 3 * F₁ s := by
  refine ⟨h₁.mul h₂, hd₁.mul hd₂, fun s => ?_, fun s => H s * Λ₂ s, hH.mul h₂, fun s => ?_⟩
  · rw [hfe₁ s, hfe₂ s]
    linear_combination (Λ₁ s * Λ₂ s) * hε
  · rw [hz s]
    ring

end MetaMathlibExt

namespace CuspForm

/-- **Goldfeld's condition (C3) for `Λ(f, s) Λ(g, s)`.** Let `N, Q ≥ 1` and let `f` and `g` be
weight-two cusp forms on `Γ₀(N)` and `Γ₀(Q)` that are eigenforms of the Fricke involutions,
`f ∣[2] W_N = ε_f f` and `g ∣[2] W_Q = ε_g g` (`CuspForm.fricke`), with `ε_f ε_g = 1`. Suppose
that `Λ(f, s) = (s - 1)³ H(s)` with `H` entire, where `Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` is
the completed `L`-function (`CuspForm.completedLFunction`). Then `F(s) = Λ(f, s) Λ(g, s)` is
entire, of rapid decay at infinity in every vertical strip, satisfies `F(2 - s) = F(s)`, and
`F(s) = (s - 1)³ F₁(s)` with `F₁` entire: the (C3) hypotheses of
`MetaMathlibExt.OesterleFundamentalIdentity.oesterle_fundamental_identity`.

The signs are Fricke eigenvalues, for which `Λ(f, 2 - s) = -ε_f Λ(f, s)`
(`CuspForm.completedLFunction_two_sub`); Oesterlé's sign `ε` in `f(-1/(Nτ)) = -ε N τ² f(τ)` is
`-ε_f`, and the product of the two signs is the same in both conventions. In Oesterlé's §4.1,
`g = f ⊗ χ`, whose sign is `χ(-N) ε(f) = ε(f)` (§2.2); the twist is not stated here.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 and §2.2 (p. 313), condition (C3) of §3
(p. 314) and §4.1, the proof of Proposition 2 (p. 319). -/
theorem goldfeld_conditionC3_completedLFunction_mul (N Q : ℕ) [NeZero N] [NeZero Q]
    (f : CuspForm (Gamma0 N) 2) (g : CuspForm (Gamma0 Q) 2) (εf εg : ℂ)
    (hf : fricke N 2 f = εf • f) (hg : fricke Q 2 g = εg • g)
    (hε : εf * εg = 1) (H : ℂ → ℂ) (hH : Differentiable ℂ H)
    (hz : ∀ s, completedLFunction N f s = (s - 1) ^ 3 * H s) :
    Differentiable ℂ (fun s => completedLFunction N f s * completedLFunction Q g s) ∧
      MetaMathlibExt.OesterleFundamentalIdentity.RapidDecayInStrips
        (fun s => completedLFunction N f s * completedLFunction Q g s) Set.univ ∧
      (∀ s, completedLFunction N f (2 - s) * completedLFunction Q g (2 - s) =
        completedLFunction N f s * completedLFunction Q g s) ∧
      ∃ F₁ : ℂ → ℂ, Differentiable ℂ F₁ ∧
        ∀ s, completedLFunction N f s * completedLFunction Q g s = (s - 1) ^ 3 * F₁ s := by
  have hfe : ∀ (M : ℕ) [NeZero M] (h : CuspForm (Gamma0 M) 2) (ε : ℂ), fricke M 2 h = ε • h →
      ∀ s, completedLFunction M h (2 - s) = -ε * completedLFunction M h s := by
    intro M _ h ε hh s
    rw [completedLFunction_two_sub, hh, completedLFunction_smul, neg_mul]
  exact MetaMathlibExt.goldfeld_conditionC3_of_mul _ _ H (-εf) (-εg)
    (differentiable_completedLFunction N f) (differentiable_completedLFunction Q g)
    (rapidDecayInStrips_completedLFunction N f) (rapidDecayInStrips_completedLFunction Q g)
    (hfe N f εf hf) (hfe Q g εg hg) (by rw [neg_mul_neg]; exact hε) hH hz

end CuspForm
