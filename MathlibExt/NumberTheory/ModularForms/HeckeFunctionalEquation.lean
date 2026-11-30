/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CuspFormRapidDecay

/-!
# Hecke's functional equation for a weight-two Fricke eigenform on `Γ₀(N)`

For `N ≥ 1` and a cusp form `f ∈ S₂(Γ₀(N))` with `f ∣[2] W_N = -ε f`, the completed
`L`-function `Λ(f, s) = N^{s/2} (2π)^{-s} Γ(s) L(f, s)` (`CuspForm.completedLFunction`) is entire,
decays rapidly in every vertical strip, satisfies `Λ(f, 2 - s) = ε Λ(f, s)`, and equals
`N^{s/2} (2π)^{-s} Γ(s) L(f, s)` for `Re s > 2`.

* `CuspForm.completedLFunction_properties_of_fricke_eq_neg_smul`: the four statements;
* `CuspForm.completedLFunction_eq_neg_smul_two_sub_of_fricke_eq_smul`: the functional equation in
  Darmon's convention, `f ∣[2] W_N = ε f` giving `Λ(f, s) = -ε Λ(f, 2 - s)`.

## References

* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society (2004), author's version, §2.4, pp. 17–18,
  (2.11) and (2.14); Exercises 8 and 9, p. 27.
-/

@[expose] public section

set_option autoImplicit false

open Complex CongruenceSubgroup ModularForm MetaMathlibExt.OesterleFundamentalIdentity
open scoped Real

namespace CuspForm

variable (N : ℕ) [NeZero N]

/-- **Hecke's functional equation for a weight-two Fricke eigenform on `Γ₀(N)`.** Let `N ≥ 1`
and let `f ∈ S₂(Γ₀(N))` be a cusp form of weight `2` for `Γ₀(N)`, with `q`-expansion
`f(z) = ∑_{n ≥ 1} aₙ e^{2πinz}` and `L`-series `L(f, s) = ∑_{n ≥ 1} aₙ n^{-s}`. Suppose that `f` is
an eigenform of the Fricke involution `f ↦ f ∣[2] W_N`, where
`(f ∣[2] W_N)(z) = N⁻¹ z⁻² f(-1/(Nz))`, with `f ∣[2] W_N = -ε f` for some `ε ∈ ℂ`. Let
`Λ(f, s)` be the completed `L`-function `N^{s/2} (2π)^{-s} Γ(s) L(f, s)`. Then:

1. `Λ(f, ·)` extends to an entire function;
2. `Λ(f, ·)` decays rapidly in every vertical strip: for every `k ≥ 0` and `σ₁ ≤ σ₂` there are
   `C` and `T` with `|Λ(f, σ + it)| |t|^k ≤ C` for `σ₁ ≤ σ ≤ σ₂` and `|t| ≥ T`;
3. `Λ(f, 2 - s) = ε Λ(f, s)` for every `s`;
4. `Λ(f, s) = N^{s/2} (2π)^{-s} Γ(s) L(f, s)` for `Re s > 2`.

No other hypothesis on `f` is needed: `f` need not be a newform. If `f ≠ 0`, then `ε = ±1`. In the
convention `w_N(f) = ε' f`, with `w_N(f)(τ) = (Nτ²)⁻¹ f(-1/(Nτ))` the Fricke transform above and
`ε' = -ε`, item 3 reads `Λ(f, s) = -ε' Λ(f, 2 - s)`.

Darmon, *Rational points on modular elliptic curves* (2004), §2.4, pp. 17–18: (2.11),
`Λ(f, s) := (2π)^{-s} Γ(s) N^{s/2} L(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt`, and (2.14),
`Λ(f, s) = -Λ(w_N(f), 2 - s) = -ε Λ(f, 2 - s)` for a newform `f` of level `N` with
`w_N(f) = ε f`; Exercises 8 and 9, p. 27. -/
theorem completedLFunction_properties_of_fricke_eq_neg_smul (f : CuspForm (Gamma0 N) 2)
    (ε : ℂ) (hf : fricke N 2 f = -ε • f) :
    Differentiable ℂ (completedLFunction N f) ∧
      RapidDecayInStrips (completedLFunction N f) Set.univ ∧
      (∀ s : ℂ, completedLFunction N f (2 - s) = ε * completedLFunction N f s) ∧
      ∀ s : ℂ, 2 < s.re → completedLFunction N f s =
        (N : ℂ) ^ (s / 2) * (2 * π) ^ (-s) * Gamma s *
          LSeries (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s := by
  refine ⟨differentiable_completedLFunction N f, rapidDecayInStrips_completedLFunction N f,
    fun s ↦ ?_, fun s hs ↦ completedLFunction_eq_LSeries N f hs⟩
  rw [completedLFunction_two_sub, hf, completedLFunction_smul]
  ring

-- **The functional equation in Darmon's convention**: if `f ∣[2] W_N = ε f`, then
-- `Λ(f, s) = -ε Λ(f, 2 - s)` (Darmon, (2.14)).
theorem completedLFunction_eq_neg_smul_two_sub_of_fricke_eq_smul (f : CuspForm (Gamma0 N) 2)
    (ε : ℂ) (hf : fricke N 2 f = ε • f) (s : ℂ) :
    completedLFunction N f s = -ε * completedLFunction N f (2 - s) := by
  have h := completedLFunction_two_sub N f (2 - s)
  rw [sub_sub_cancel, hf, completedLFunction_smul] at h
  rw [h]
  ring

end CuspForm
