/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TypeKEpsilon
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs

/-!
# Congruent forms modulo λ satisfy the same coefficient recurrences modulo λ

* `MetaMathlibExt.CongruentForms.congruent_forms_coeff_recurrence_transfer`: for a local subring
  `O` of `ℂ` with maximal ideal `𝔪` and modular forms `f ≡ f' (mod 𝔪)` on `Γ₁(N)` with
  coefficients in `O`, `f ≢ 0` if and only if `f' ≢ 0` modulo `𝔪`; and for every natural number
  `p`, all `e ≡ e'` in `O` and every `a ∈ O`, if the coefficients of `f` satisfy
  `c_{pn} + e c_{n/p} ≡ a cₙ (mod 𝔪)` for every `n` (with `c_{n/p} = 0` when `p ∤ n`), then the
  coefficients of `f'` satisfy the same congruences with `e'` in place of `e`. For forms of types
  `(k, ε)` and `(k', ε')` on `Γ₀(N)`, a prime `p ∤ N`, `e = ε(p) p^(k-1)` and
  `e' = ε'(p) p^(k'-1)`, formula (1.6.1) of Deligne–Serre turns these congruences into
  `f | T_p ≡ a f (mod 𝔪)` and `f' | T_p ≡ a f' (mod 𝔪)`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, (1.6.1), p. 509, §6.6 and Théorème 6.7, p. 521, and §6.8, p. 522.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane CongruenceSubgroup ModularFormClass
open scoped MatrixGroups

namespace MetaMathlibExt.CongruentForms

variable (O : Subring ℂ) [IsLocalRing O]

-- `z ∈ ℂ` is the image of an element of the maximal ideal of `O`: `z ∈ 𝔪`.
def InMax (z : ℂ) : Prop := ∃ y ∈ IsLocalRing.maximalIdeal O, (y : ℂ) = z

variable {O}

-- `𝔪` is closed under subtraction, addition and multiplication by `O`, and contains `0`.
theorem InMax.sub {z w : ℂ} (hz : InMax O z) (hw : InMax O w) : InMax O (z - w) := by
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨y', hy', rfl⟩ := hw
  exact ⟨y - y', Ideal.sub_mem _ hy hy', by push_cast; ring⟩

theorem InMax.add {z w : ℂ} (hz : InMax O z) (hw : InMax O w) : InMax O (z + w) := by
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨y', hy', rfl⟩ := hw
  exact ⟨y + y', Ideal.add_mem _ hy hy', by push_cast; ring⟩

theorem InMax.mul_left {c z : ℂ} (hc : c ∈ O) (hz : InMax O z) : InMax O (c * z) := by
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨⟨c, hc⟩ * y, Ideal.mul_mem_left _ _ hy, by push_cast; rfl⟩

theorem InMax.zero : InMax O 0 := ⟨0, Ideal.zero_mem _, by simp⟩

/-- **Congruent forms modulo λ satisfy the same coefficient recurrences modulo λ** (Deligne–Serre,
§6.8). Let `O` be a local subring of `ℂ`, with maximal ideal `𝔪`; for instance the valuation ring
of a finite place `λ'` of a number field `K' ⊂ ℂ`. Write `InMax O z` for `z ∈ 𝔪`. Let
`f = ∑ cₙ qⁿ` and `f' = ∑ c'ₙ qⁿ` be modular forms on `Γ₁(N)` of weights `k` and `k'`, with every
`cₙ ∈ O` and `f ≡ f' (mod 𝔪)`: `cₙ - c'ₙ ∈ 𝔪` for every `n`. Then:
* some `cₙ` lies outside `𝔪` if and only if some `c'ₙ` does: `f ≢ 0 (mod 𝔪)` if and only if
  `f' ≢ 0 (mod 𝔪)`;
* for every natural number `p`, all `e, e' ∈ O` with `e ≡ e' (mod 𝔪)` and every `a ∈ O`: if
  `c_{pn} + e c_{n/p} ≡ a cₙ (mod 𝔪)` for every `n`, with `c_{n/p} = 0` when `p ∤ n`, then
  `c'_{pn} + e' c'_{n/p} ≡ a c'ₙ (mod 𝔪)` for every `n`, with `c'_{n/p} = 0` when `p ∤ n`.

The scalars `e` and `e'` are arbitrary elements of `O` with `e ≡ e' (mod 𝔪)`, tied neither to `p`
nor to the weights, so the second item transfers a coefficient recurrence from `f` to `f'`.

**Remark.** Let `f` and `f'` be of types `(k, ε)` and `(k', ε')` on `Γ₀(N)`, let `p ∤ N` be a
prime, and take `e = ε(p) p^(k-1)` and `e' = ε'(p) p^(k'-1)`, assumed in `O` and congruent modulo
`𝔪`. By formula (1.6.1), the coefficient of `qⁿ` in `f | T_p` is `c_{pn} + e c_{n/p}`, and
likewise for `f'`. The hypothesis of the second item then says `f | T_p ≡ a f (mod 𝔪)`, which for
`O` the valuation ring of `λ'` is (6.6.1): `f` is an eigenvector of `T_p` modulo `λ'` with
eigenvalue the reduction of `a`; the conclusion says the same of `f'`. The first item carries the
hypothesis `f ≢ 0 (mod λ')` of Théorème 6.7 from `f` to `f'`.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §6.8, p. 522 (the congruence on `ε(p) p^(k-1)` "entraîne la première pourvu que
f ≡ f′ (mod λ′)"), with §6.6, (6.6.1) and Théorème 6.7, p. 521, and (1.6.1), p. 509. -/
theorem congruent_forms_coeff_recurrence_transfer {N : ℕ} {k k' : ℤ}
    (f : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (f' : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k')
    (hf : ∀ n, qCoeff f n ∈ O)
    (hcong : ∀ n, InMax O (qCoeff f n - qCoeff f' n)) :
    ((∃ n, ¬InMax O (qCoeff f n)) ↔ ∃ n, ¬InMax O (qCoeff f' n)) ∧
    ∀ (e e' : ℂ), e ∈ O → e' ∈ O → InMax O (e - e') → ∀ (p : ℕ) (a : ℂ), a ∈ O →
      (∀ n, InMax O (qCoeff f (p * n) + e * (if p ∣ n then qCoeff f (n / p) else 0) -
        a * qCoeff f n)) →
      ∀ n, InMax O (qCoeff f' (p * n) + e' * (if p ∣ n then qCoeff f' (n / p) else 0) -
        a * qCoeff f' n) := by
  refine ⟨⟨fun ⟨n, hn⟩ => ⟨n, fun h => hn ?_⟩, fun ⟨n, hn⟩ => ⟨n, fun h => hn ?_⟩⟩, ?_⟩
  · have := (hcong n).add h
    simpa using this
  · have := h.sub (hcong n)
    simpa using this
  · intro e e' he he' hee p a ha hfe n
    have hdiv : InMax O ((if p ∣ n then qCoeff f' (n / p) else 0) * e' -
        (if p ∣ n then qCoeff f (n / p) else 0) * e) := by
      split_ifs
      · have h1 : (qCoeff f' (n / p)) * e' - qCoeff f (n / p) * e =
            -(e' * (qCoeff f (n / p) - qCoeff f' (n / p))) - qCoeff f (n / p) * (e - e') := by ring
        rw [h1]
        have := (InMax.zero (O := O)).sub ((hcong (n / p)).mul_left he')
        refine (by simpa using this : InMax O (-(e' * (qCoeff f (n / p) - qCoeff f' (n / p))))).sub
          ((hee.mul_left (hf (n / p))))
      · simpa using (InMax.zero (O := O))
    have key : qCoeff f' (p * n) + e' * (if p ∣ n then qCoeff f' (n / p) else 0) -
        a * qCoeff f' n =
        (qCoeff f (p * n) + e * (if p ∣ n then qCoeff f (n / p) else 0) - a * qCoeff f n) -
          (qCoeff f (p * n) - qCoeff f' (p * n)) +
          ((if p ∣ n then qCoeff f' (n / p) else 0) * e' -
            (if p ∣ n then qCoeff f (n / p) else 0) * e) +
          a * (qCoeff f n - qCoeff f' n) := by ring
    rw [key]
    exact (((hfe n).sub (hcong (p * n))).add hdiv).add ((hcong n).mul_left ha)

end MetaMathlibExt.CongruentForms
