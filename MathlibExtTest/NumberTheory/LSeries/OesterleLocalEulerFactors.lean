/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleLocalEulerFactors

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleLocalEulerFactors`. -/

open MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity MetaMathlibExt.AbsMoebiusKronecker
open scoped LSeries.notation

namespace OesterleLocalEulerFactorsTest

#check @eulerFactor_shape_of_kroneckerSym

/-- At an inert prime the local factor is `1` for `Re s > 1/2`. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) {g α β α' β' : ℕ → ℂ} {b : ℕ → ℝ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (hC1 : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ (b ⍟ b) n)
    {p : ℕ} (hp : p.Prime) (hb : ∀ i, b (p ^ i) = b 1 * (nu D (p ^ i) : ℝ))
    (hinert : kroneckerSym D p = -1) {s : ℂ} (hs : 1 / 2 < s.re) :
    eulerFactor α β α' β' p s = 1 :=
  (eulerFactor_shape_of_kroneckerSym hD hg hprod hC2 hC1 hp hb).1 hinert s hs

/-- At a ramified prime the polynomial factor has `|u|, |v| ≤ √p`, as the page states. -/
example {D : ℤ} (hD : IsFundamentalDiscriminant D) {g α β α' β' : ℕ → ℂ} {b : ℕ → ℝ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (hC1 : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ (b ⍟ b) n)
    {p : ℕ} (hp : p.Prime) (hb : ∀ i, b (p ^ i) = b 1 * (nu D (p ^ i) : ℝ))
    (hram : kroneckerSym D p = 0) :
    ∃ u v : ℂ, ‖u‖ ≤ √p ∧ ‖v‖ ≤ √p ∧ ∀ s : ℂ, 1 / 2 < s.re →
      eulerFactor α β α' β' p s = (1 + u * (p : ℂ) ^ (-s)) * (1 + v * (p : ℂ) ^ (-s)) := by
  obtain ⟨u, v, hu, hv, hs⟩ :=
    (eulerFactor_shape_of_kroneckerSym hD hg hprod hC2 hC1 hp hb).2 hram
  have hbound : ∀ e : ℂ, (e = α p ∨ e = β p ∨ e = 0) → ‖e‖ ≤ √p := by
    rintro e (rfl | rfl | rfl)
    · exact (hC2 p hp).1
    · exact (hC2 p hp).2.1
    · simp
  refine ⟨u, v, hbound u hu, hbound v hv, fun s hs' => ?_⟩
  rw [hs s hs', eulerFactor]
  simp

#check @MetaMathlibExt.OesterleFundamentalIdentity.eulerFactor_shape_of_kroneckerSym_neg

end OesterleLocalEulerFactorsTest
