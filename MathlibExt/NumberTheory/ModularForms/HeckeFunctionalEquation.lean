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

For `N ≥ 1` and a cusp form `f ∈ S₂(Γ₀(N))` with `f ∣[2] W_N = ε f`, the completed
`L`-function `Λ(f, s) = N^{s/2} ∫₀^∞ f(it) t^{s-1} dt` (`CuspForm.completedLFunction`) satisfies
`Λ(f, s) = -ε Λ(f, 2 - s)` for every `s`
(`CuspForm.completedLFunction_eq_neg_smul_two_sub_of_fricke_eq_smul`), the form of Darmon's
(2.14). That `Λ(f, ·)` is entire, decays rapidly in every vertical strip and equals
`N^{s/2} (2π)^{-s} Γ(s) L(f, s)` for `Re s > 2` is `CuspForm.differentiable_completedLFunction`,
`CuspForm.rapidDecayInStrips_completedLFunction` and `CuspForm.completedLFunction_eq_LSeries`.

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

-- **The functional equation for `f ∣[2] W_N = ε f`**: then `Λ(f, s) = -ε Λ(f, 2 - s)`, the form
-- of Darmon's (2.14).
theorem completedLFunction_eq_neg_smul_two_sub_of_fricke_eq_smul (f : CuspForm (Gamma0 N) 2)
    (ε : ℂ) (hf : fricke N 2 f = ε • f) (s : ℂ) :
    completedLFunction N f s = -ε * completedLFunction N f (2 - s) := by
  have h := completedLFunction_two_sub N f (2 - s)
  rw [sub_sub_cancel, hf, completedLFunction_smul] at h
  rw [h]
  ring

end CuspForm
