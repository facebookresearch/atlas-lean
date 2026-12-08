/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleParameterChange

/-! Tests for `MathlibExt.NumberTheory.LSeries.OesterleParameterChange`. -/

namespace OesterleParameterChangeTest

#check @MetaMathlibExt.OesterleFundamentalIdentity.exists_params_localShapeBelow

open MetaMathlibExt MetaMathlibExt.OesterleFundamentalIdentity
open scoped LSeries.notation

-- The returned parameters keep the Euler factor at `s = 1` at every prime and give the factors
-- below `U` Oesterlé's shape.
example {D : ℤ} (hD : IsFundamentalDiscriminant D) {g α β α' β' : ℕ → ℂ} {b : ℕ → ℝ}
    (hg : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable g s)
    (hprod : ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : Nat.Primes => eulerFactor α β α' β' p s) (LSeries g s))
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (hC1 : ∀ n ≠ 0, ‖g n * (n : ℂ) ^ (-(1 / 2 : ℂ))‖ ≤ (b ⍟ b) n)
    (hb : ∀ p : ℕ, p.Prime → ∀ i, b (p ^ i) = (AbsMoebiusKronecker.nu D (p ^ i) : ℝ))
    {P : Finset ℕ} {U V : ℝ}
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p : ℝ) < U ∧ kroneckerSym D p = 0)
    (hV : ∀ p : ℕ, p.Prime → (p : ℝ) < U → kroneckerSym D p ≠ 0 → kroneckerSym D p ≠ -1 →
      V ≤ p)
    (hone : ∀ p q : ℕ, p.Prime → q.Prime → (p : ℝ) < U → (q : ℝ) < U →
      kroneckerSym D p ≠ 0 → kroneckerSym D p ≠ -1 →
      kroneckerSym D q ≠ 0 → kroneckerSym D q ≠ -1 → p = q) :
    ∃ α₁ β₁ α₁' β₁' : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → eulerFactor α₁ β₁ α₁' β₁' p 1 = eulerFactor α β α' β' p 1) ∧
        LocalShapeBelow α₁ β₁ α₁' β₁' P U V := by
  obtain ⟨α₁, β₁, α₁', β₁', -, hfac, -, hshape⟩ :=
    exists_params_localShapeBelow hD hg hprod hC2 hC1 hb hP hV hone
  exact ⟨α₁, β₁, α₁', β₁', fun p hp => hfac p hp 1 (by norm_num), hshape⟩

end OesterleParameterChangeTest
