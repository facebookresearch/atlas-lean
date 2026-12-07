/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.IrreducibilityWeightOne
public import MathlibExt.NumberTheory.PrimeCounting.UpperDensityOfMeanSquare
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-!
# The sets `X_η` of Deligne–Serre from Rankin's bound

* `MetaMathlibExt.DeligneSerre41.IntegralModelWeightOne`: an integral model of a weight-one
  eigenform with its Galois conjugates, as an explicit hypothesis.
* `MetaMathlibExt.DeligneSerre41.XEta`: the statement of Proposition 5.5 of Deligne–Serre.
* `MetaMathlibExt.DeligneSerre41.xEta_of_rankin`: Proposition 5.5 from Rankin's bound and the
  integral model.
-/

@[expose] public section

open CongruenceSubgroup ModularFormClass NumberField
open MetaMathlibExt MetaMathlibExt.UniformBoundModL

namespace MetaMathlibExt.DeligneSerre41

/-- **An integral model of a weight-one eigenform, with its Galois conjugates**, as an explicit
hypothesis. Let `f ≠ 0` be a modular form of type `(1, ε)` on `Γ₀(N)` which is an eigenform of the
Hecke operators `T_p`, `p ∤ N`, with eigenvalues `a p`, in the form of its `q`-coefficients. Then
there are a number field `K` with an embedding `σK : K → ℂ`, integers `a' p` and `e' d` of `K` with
`σK (a' p) = a p` and `σK (e' d) = ε d`, integers `b n` of `K`, and a nonzero modular form `g` of
type `(1, ε)` with the same eigenvalues and `q`-coefficients `σK (b n)`; and for every embedding
`τ : K → ℂ` a nonzero eigenform `gτ` of type `(1, τ ∘ e')` with eigenvalues `τ (a' p)` and
`q`-coefficients `τ (b n)`, the conjugate of `g` by `τ`. The forms `g` and `gτ` are cusp forms
if `f` is one. Deligne and Serre's Proposition 2.7 gives the integral lattice, integrality of the
Hecke eigenvalues and their conjugation law for cusp forms. Proposition 5.5 uses that cuspidal
case. The hypothesis here also covers noncuspidal eigenforms.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 2.7, (2.7.1)–(2.7.4), and its proof, p. 512; the proof of
Proposition 5.5, p. 520. -/
def IntegralModelWeightOne : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1), f ≠ 0 →
    ModularForm.HasNebentypus ε f → ∀ a : ℕ → ℂ,
    (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σK : K →+* ℂ)
      (a' : ℕ → 𝓞 K) (e' : ZMod N → 𝓞 K) (b : ℕ → 𝓞 K) (g : ModularForm (Gamma1 N) 1),
      (∀ p : ℕ, p.Prime → ¬p ∣ N → σK (a' p) = a p) ∧ (∀ d, σK (e' d) = ε d) ∧
      g ≠ 0 ∧ ModularForm.HasNebentypus ε g ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff g (p * n) + ε (p : ZMod N) *
        (if p ∣ n then qCoeff g (n / p) else 0) = a p * qCoeff g n) ∧
      (∀ n, σK (b n) = qCoeff g n) ∧
      ((∃ h : CuspForm (Gamma1 N) 1, ⇑h = ⇑f) → ∃ h : CuspForm (Gamma1 N) 1, ⇑h = ⇑g) ∧
      ∀ τ : K →+* ℂ, ∃ (ετ : DirichletCharacter ℂ N) (gτ : ModularForm (Gamma1 N) 1),
        (∀ d, ετ d = τ (e' d)) ∧ (∀ n, qCoeff gτ n = τ (b n)) ∧ gτ ≠ 0 ∧
        ModularForm.HasNebentypus ετ gτ ∧
        ((∃ h : CuspForm (Gamma1 N) 1, ⇑h = ⇑f) → ∃ h : CuspForm (Gamma1 N) 1, ⇑h = ⇑gτ) ∧
        ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff gτ (p * n) + ετ (p : ZMod N) *
          (if p ∣ n then qCoeff gτ (n / p) else 0) = τ (a' p) * qCoeff gτ n

/-- **The sets `X_η`** of Deligne–Serre §5, as an explicit hypothesis: for a nonzero cusp form of
type `(1, ε)` on `Γ₀(N)`, for a Dirichlet character `ε` modulo `N`, with `T_p`-eigenvalues `a p`
for primes `p ∤ N`, for every `η > 0` there are a set `X` of primes of upper Dirichlet density at
most `η` and a finite set `Y ⊂ ℂ` with `a p ∈ Y` for every prime `p ∤ N`, `p ∉ X`. Deligne and
Serre deduce this from Rankin's bound (5.1.1); `xEta_of_rankin` proves it from
`IrreducibilityWeightOne.Rankin511` and `IntegralModelWeightOne`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 5.5 and its proof, pp. 519–520. -/
def XEta : Prop :=
  ∀ (N : ℕ) [NeZero N] (ε : DirichletCharacter ℂ N) (f : ModularForm (Gamma1 N) 1),
    (∃ g : CuspForm (Gamma1 N) 1, ⇑g = ⇑f) → f ≠ 0 → ModularForm.HasNebentypus ε f →
    ∀ a : ℕ → ℂ, (∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) →
    ∀ η > 0, ∃ X : Set ℕ, UpperDensityLE X η ∧
      ∃ Y : Finset ℂ, ∀ p : ℕ, p.Prime → ¬p ∣ N → p ∉ X → a p ∈ Y

/-- **Proposition 5.5 of Deligne–Serre from Rankin's bound.** Rankin's bound (5.1.1) in weight one
(`IrreducibilityWeightOne.Rankin511`) and an integral model of the eigenform with its Galois
conjugates (`IntegralModelWeightOne`) give the sets `X_η` (`XEta`): for a nonzero cusp form of type
`(1, ε)` on `Γ₀(N)`, for a Dirichlet character `ε` modulo `N`, with `T_p`-eigenvalues `a p` for
primes `p ∤ N`, and every `η > 0`, the `a p`, `p ∤ N`, lie in a finite set outside a set of primes
of upper density at most `η`.

The proof is that of Deligne and Serre, worked out here. Let `K` be the field of the integral model,
`r = [K : ℚ]` its number of embeddings and `c = r / η`. Rankin's bound for each conjugate form `gτ`
and `UpperDensityOfMeanSquare.upperDensityLE_of_meanSquare`, with `b_τ(p) = ‖τ (a' p)‖²`, show that
the primes `p ∤ N` with `∑_τ ‖τ (a' p)‖² > c` have upper density at most `r / c = η`. For the other
primes `p ∤ N`, every conjugate of the algebraic integer `a' p` has absolute value at most `√c`, so
`a' p` lies in a finite set (`NumberField.Embeddings.finite_of_norm_le`), and `a p = σK (a' p)` lies
in its image.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 5.5 and its proof, pp. 519–520. -/
theorem xEta_of_rankin (hR : IrreducibilityWeightOne.Rankin511) (hInt : IntegralModelWeightOne) :
    XEta := by
  intro N _ ε f hcusp hf0 hfε a ha η hη
  obtain ⟨K, _, _, σK, a', e', b, g, ha', -, -, -, -, -, -, hconj⟩ := hInt N ε f hf0 hfε a ha
  choose ετ gτ _hετ _hgτb hgτ0 hgτε hgτcusp hgτa using hconj
  -- Rankin's bound for each conjugate form
  have hRτ := fun τ : K →+* ℂ ↦ hR N (ετ τ) (gτ τ) (hgτcusp τ hcusp) (hgτ0 τ) (hgτε τ)
    (fun p ↦ τ (a' p)) (hgτa τ)
  have hr : (0 : ℝ) < Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card K ℂ]
    exact_mod_cast Module.finrank_pos
  have hc : 0 < (Fintype.card (K →+* ℂ) : ℝ) / η := div_pos hr hη
  have hX := UpperDensityOfMeanSquare.upperDensityLE_of_meanSquare N
    (fun (τ : K →+* ℂ) p ↦ ‖τ (a' p)‖ ^ 2) (fun _ _ ↦ by positivity)
    (fun τ ↦ (hRτ τ).1) (fun τ ↦ (hRτ τ).2) hc
  rw [div_div_cancel₀ hr.ne'] at hX
  have hfin := NumberField.Embeddings.finite_of_norm_le K ℂ
    (Real.sqrt ((Fintype.card (K →+* ℂ) : ℝ) / η))
  refine ⟨_, hX, hfin.toFinset.image σK, fun p hp hpN hpX ↦ Finset.mem_image.2
    ⟨(a' p : K), hfin.mem_toFinset.2 ⟨(a' p).isIntegral_coe, fun τ ↦ ?_⟩, ha' p hp hpN⟩⟩
  have hle : ∑ τ' : K →+* ℂ, ‖τ' (a' p)‖ ^ 2 ≤ (Fintype.card (K →+* ℂ) : ℝ) / η :=
    not_lt.1 fun h ↦ hpX ⟨hpN, h⟩
  have hτ : ‖τ (a' p)‖ ^ 2 ≤ (Fintype.card (K →+* ℂ) : ℝ) / η :=
    (Finset.single_le_sum (fun τ' _ ↦ by positivity) (Finset.mem_univ τ)).trans hle
  exact Real.le_sqrt_of_sq_le hτ

end MetaMathlibExt.DeligneSerre41
