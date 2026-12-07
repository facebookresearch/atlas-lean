/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.LinearIndependentOfDvd

/-!
# `p`-adic independence from divisibility: API checks
-/

#check @PadicInt.linearIndependent_and_saturated_of_dvd
#check @PadicInt.card_le_finrank_of_dvd
#check @PadicInt.dvd_of_sum_smul_eq_smul
#check @PadicInt.nsmulSaturated_span_of_dvd

/-- The quotient by the span has no `p`-torsion: iterating saturation, `p ^ k • ψ` in the span
puts `ψ` in the span. -/
example {p : ℕ} [Fact p.Prime] {ι N : Type} [Fintype ι] [AddCommGroup N] [Module ℤ_[p] N]
    (hN : ∀ x : N, (p : ℤ_[p]) • x = 0 → x = 0) (e : ι → N)
    (he : ∀ n : ι → ℤ, (∃ y : N, ∑ i, (n i : ℤ_[p]) • e i = (p : ℤ_[p]) • y) →
      ∀ i, (p : ℤ) ∣ n i) (k : ℕ) (ψ : N)
    (hψ : (p : ℤ_[p]) ^ k • ψ ∈ Submodule.span ℤ_[p] (Set.range e)) :
    ψ ∈ Submodule.span ℤ_[p] (Set.range e) := by
  induction k generalizing ψ with
  | zero => simpa using hψ
  | succ k ih =>
    apply (PadicInt.linearIndependent_and_saturated_of_dvd hN e he).2
    apply ih
    rwa [smul_smul, ← pow_succ]
