/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.SecretSharing.Additive
public import Mathlib.Data.ZMod.Basic

/-!
# Local truncation of two-party additive shares
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Crypto.Protocols.SecretSharing

/-- Two additive shares with first share `x + r` and second share `-r`, certified by
`additive_sharing_spec`. -/
def localTruncationShares (ℓ : ℕ) (x r : ZMod (2 ^ ℓ)) :
    {σ : Fin 2 → ZMod (2 ^ ℓ) // ∑ i, σ i = x} :=
  let seed : Fin 1 → ZMod (2 ^ ℓ) := fun _ => x + r
  ⟨Fin.snoc seed (x - ∑ i, seed i),
    (additive_sharing_spec (m := 1) (by decide) x).1 seed⟩

/-- **Local truncation of two-party additive shares.** Let `N = 2 ^ ℓ`, `B = 2 ^ ℓx`,
and `D = 2 ^ ℓD`, with `ℓx + 1 < ℓ` and `ℓD ≤ ℓx`. For a residue whose unsigned
representative lies in `[0, B] ∪ [N - B, N)`, sample `r` uniformly modulo `N` and form
shares `x₀ = x + r` and `x₁ = -r`. Each party truncates locally by `ℓD` bits using
the displayed unsigned and negative-magnitude formulas. In the second formula, a zero
share is represented by `N`, so its negative magnitude is zero.

The sum of the local outputs equals the signed truncation of `x` plus an integer error
in `{-1, 0, 1}`, modulo `N`, with probability at least `1 - 2 ^ (ℓx + 1) / 2 ^ ℓ`.
The same guarantee holds for every `r` with `B ≤ r.val < N - B`.

Source: Payman Mohassel and Yupeng Zhang, *SecureML: A System for Scalable
Privacy-Preserving Machine Learning*, IEEE Symposium on Security and Privacy, 2017,
DOI 10.1109/SP.2017.12, Section IV-A, Theorem 1, and Appendix B. -/
theorem_wanted localTruncation (ℓ ℓx ℓD : ℕ) (hℓ : ℓx + 1 < ℓ) (hD : ℓD ≤ ℓx)
    (x : ZMod (2 ^ ℓ))
    (hx : x.val ≤ 2 ^ ℓx ∨ 2 ^ ℓ - 2 ^ ℓx ≤ x.val ∧ x.val < 2 ^ ℓ) :
    let N := 2 ^ ℓ
    let B := 2 ^ ℓx
    let D := 2 ^ ℓD
    let target : ZMod N :=
      if x.val ≤ B then (x.val / D : ℕ)
      else (N - (N - x.val) / D : ℕ)
    let good : ZMod N → Prop := fun r =>
      let σ := (localTruncationShares ℓ x r).val
      let x₀ := σ 0
      let x₁ := σ 1
      let x₁repr := if x₁.val = 0 then N else x₁.val
      let t₀ : ZMod N := (x₀.val / D : ℕ)
      let t₁ : ZMod N := (N - (N - x₁repr) / D : ℕ)
      ∃ e : ℤ, (e = -1 ∨ e = 0 ∨ e = 1) ∧ t₀ + t₁ = target + (e : ZMod N)
    (1 - (2 : ℝ) ^ (ℓx + 1) / (2 : ℝ) ^ ℓ ≤
      ((Cslib.Probability.PMF.uniformOfFintype (ZMod N)).toOuterMeasure
        {r | good r}).toReal) ∧
    (∀ r : ZMod N, B ≤ r.val → r.val < N - B → good r)

end Cslib.Crypto.Protocols.SecretSharing

end
