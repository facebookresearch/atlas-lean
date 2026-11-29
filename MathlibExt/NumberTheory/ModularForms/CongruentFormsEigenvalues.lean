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
# Congruent forms modulo λ have the same eigenvalues modulo λ

* `MetaMathlibExt.CongruentForms.congruent_forms_eigenvalue`: for a local subring `O` of `ℂ` with
  maximal ideal `𝔪` and modular forms `f ≡ f' (mod 𝔪)` on `Γ₁(N)` with coefficients in `O`,
  `f ≢ 0` if and only if `f' ≢ 0`, and an eigenvector of `T_p` modulo `𝔪` with eigenvalue `a` gives
  another, as soon as the coefficients `e ≡ e'` of formula (1.6.1) agree modulo `𝔪`.

## References

* P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, §6.8, p. 522.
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

/-- **Congruent forms modulo λ have the same eigenvalues modulo λ** (Deligne–Serre, §6.8). Let `O`
be a local subring of `ℂ`, with maximal ideal `𝔪`; for instance the valuation ring of a finite place
`λ'` of a number field `K' ⊂ ℂ`. Write `InMax O z` for `z ∈ 𝔪`. Let `f = ∑ cₙ qⁿ` and
`f' = ∑ c'ₙ qⁿ` be modular forms on `Γ₁(N)` of weights `k` and `k'` (for instance of types `(k, ε)`
and `(k', ε')` on `Γ₀(N)`), with every `cₙ ∈ O` and `f ≡ f' (mod 𝔪)`: `cₙ - c'ₙ ∈ 𝔪` for every `n`.
Then:
* `f ≢ 0` if and only if `f' ≢ 0 (mod 𝔪)`;
* let `e, e' ∈ O` with `e ≡ e' (mod 𝔪)`, for instance `e = ε(p) p^(k-1)` and
  `e' = ε'(p) p^(k'-1)` for a prime `p ∤ N`, and let `a ∈ O`. If
  `c_{pn} + e c_{n/p} ≡ a cₙ (mod 𝔪)` for every `n`, with `c_{n/p} = 0` when `p ∤ n`, that is, if
  `f` is an eigenvector of `T_p` modulo `𝔪` with eigenvalue the reduction of `a` (formula (1.6.1)),
  then so is `f'`, with the same eigenvalue.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
(1974), 507–530, §6.8, p. 522 (the congruence on `ε(p) p^(k-1)` "entraîne la première pourvu que
f ≡ f′ (mod λ′)"), with §6.6 and (6.6.1), p. 521, and (1.6.1), p. 509. -/
theorem congruent_forms_eigenvalue {N : ℕ} {k k' : ℤ}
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
