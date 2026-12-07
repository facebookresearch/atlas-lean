/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits Mathlib as a whole:
https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
-/

/-
Adapted from https://github.com/anthropics/fermats-last-theorem, compared with the
source file at commit `6e837e75355538c7f80bab5b956861e86c4eacc2`:
`Definitions/Def_MvFormalGroup_CartierModuleIntVerschiebung.lean`
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
Adaptations copyright (c) Meta Platforms, Inc. and affiliates, under the
license in the root LICENSE file.
-/

module

public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.WittVector.Teichmuller

/-!
# The Witt vector Frobenius of a Teichmüller representative

For a prime `p` and a commutative ring `A`, the Witt vector Frobenius maps the Teichmüller
representative `[a]` of `a ∈ A` to `[a ^ p]` (`WittVector.frobenius_teichmuller_eq`). No
characteristic hypothesis is needed: the two sides are polynomial functions of the Witt vector
`[a]` (`WittVector.teichmuller_coeff_zero_isPoly`, `WittVector.teichmuller_coeff_zero_pow_isPoly`),
and they have the same ghost components.
-/

public section

universe u

namespace WittVector

open MvPolynomial

variable (p : ℕ) [Fact p.Prime]

/-- For a prime `p`, the map sending a Witt vector `x` over a commutative ring to the Teichmüller
representative `[x₀]` of its zeroth coefficient is a polynomial function (`WittVector.IsPoly`). -/
theorem teichmuller_coeff_zero_isPoly :
    WittVector.IsPoly p fun (S : Type u) (_ : CommRing S) (x : WittVector p S) =>
      WittVector.teichmuller p (x.coeff 0) := by
  refine ⟨⟨fun n => if n = 0 then X 0 else 0, ?_⟩⟩
  intro S _ x
  funext n
  cases n with
  | zero => simp [WittVector.teichmuller_coeff_zero]
  | succ n => simp [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos n)]

/-- For a prime `p`, the map sending a Witt vector `x` over a commutative ring to the Teichmüller
representative `[x₀ ^ p]` of the `p`-th power of its zeroth coefficient is a polynomial function
(`WittVector.IsPoly`). -/
theorem teichmuller_coeff_zero_pow_isPoly :
    WittVector.IsPoly p fun (S : Type u) (_ : CommRing S) (x : WittVector p S) =>
      WittVector.teichmuller p (x.coeff 0 ^ p) := by
  refine ⟨⟨fun n => if n = 0 then X 0 ^ p else 0, ?_⟩⟩
  intro S _ x
  funext n
  cases n with
  | zero =>
    rw [WittVector.teichmuller_coeff_zero]
    simp
  | succ n =>
    rw [WittVector.teichmuller_coeff_pos p _ _ (Nat.succ_pos n)]
    simp

/-- **The Frobenius of a Teichmüller representative**: for a prime `p` and an element `a` of a
commutative ring `A`, the Witt vector Frobenius maps `[a]` to `[a ^ p]`. -/
theorem frobenius_teichmuller_eq {A : Type u} [CommRing A] (a : A) :
    WittVector.frobenius (WittVector.teichmuller p a) = WittVector.teichmuller p (a ^ p) := by
  have hf : WittVector.IsPoly p fun (S : Type u) (_ : CommRing S) (x : WittVector p S) =>
      WittVector.frobenius (WittVector.teichmuller p (x.coeff 0)) :=
    @WittVector.IsPoly.comp p _ _ (WittVector.frobenius_isPoly p) (teichmuller_coeff_zero_isPoly p)
  have key := WittVector.IsPoly.ext hf (teichmuller_coeff_zero_pow_isPoly p) (fun S _ x n => by
    simp only [WittVector.ghostComponent_frobenius, WittVector.ghostComponent_teichmuller]
    rw [← pow_mul, ← pow_succ']) A (WittVector.teichmuller p a)
  simpa only [WittVector.teichmuller_coeff_zero] using key

end WittVector
