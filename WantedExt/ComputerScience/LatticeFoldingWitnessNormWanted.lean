/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.AjtaiRelaxedBinding

/-!
# Worst-case norm bounds for folding lattice witnesses

Without norm reduction, the statement gives an exponential upper bound for binary-tree folding
and a linear upper bound for folding in fresh bounded witnesses. Neither bound is asserted tight.

Source: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and
Its Applications to Succinct Proof Systems*, ASIACRYPT 2025, IACR ePrint 2024/257,
Section 1 (contributions).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- **Worst-case norm bounds for folding lattice witnesses without norm reduction.**
Let `𝒞` be a strong sampling set in `(ZMod q)[X]/(X^(2^j) + 1)` with `0 < q`, let
`B ≥ 0` bound the centered coefficient norms of the initial witnesses, and let each
challenge's lifted multiplication operator norm be at most `γ ≥ 0`. One fold has
norm at most `(1 + γ) * B`. A binary folding tree `W`, whose leaves are bounded by
`B` and whose parents fold their two children, has norm at most `(1 + γ)^k * B`
at every node of level `k`. Accumulating a running witness with fresh witnesses
bounded by `B` has norm at most `(1 + k * γ) * B` after `k` steps.

If the corresponding budget at `k` is strictly below `β`, every tree node at every
level `i ≤ k`, respectively every accumulated witness at every step `i ≤ k`, has
norm strictly below `β`. These are sufficient norm-range guarantees; actual norms
can be smaller. Their binding interpretation requires the parameterized Module-SIS
setting of `ajtaiRelaxedBinding`.

Norms are `ajtaiVectorNorm`, the maximum coefficient norm of the centered lifts.
The positive modulus allows the centered-lift norm comparison. Strong sampling requires the
difference of any two distinct challenges to be a unit. The norm bound on each individual
challenge is a separate hypothesis. Folding takes place in the modular ring before centering.

Source: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and
Its Applications to Succinct Proof Systems*, ASIACRYPT 2025, IACR ePrint 2024/257,
Section 1 (contributions). -/
theorem_wanted foldingWitnessNormBounds {q j m : ℕ} (hq : 0 < q)
    (𝒞 : Finset (AjtaiRing q j)) (h𝒞 : IsStrongSamplingSet 𝒞)
    (B γ : ℝ) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (h𝒞short : ∀ c ∈ 𝒞,
      AdjoinRoot.mulCoeffOpNorm (ajtaiMonic j) (ajtaiLift c) ≤ γ)
    (w₁ w₂ : Fin m → AjtaiRing q j)
    (hw₁ : ajtaiVectorNorm w₁ ≤ B) (hw₂ : ajtaiVectorNorm w₂ ≤ B)
    (c : AjtaiRing q j) (hc : c ∈ 𝒞)
    (W : ℕ → ℕ → (Fin m → AjtaiRing q j))
    (cLev : ℕ → ℕ → AjtaiRing q j)
    (hW0 : ∀ n, ajtaiVectorNorm (W 0 n) ≤ B)
    (hcLev : ∀ i n, cLev i n ∈ 𝒞)
    (hLev : ∀ i n, W (i + 1) n = W i (2 * n) + cLev i n • W i (2 * n + 1))
    (wStep v : ℕ → Fin m → AjtaiRing q j) (cStep : ℕ → AjtaiRing q j)
    (hwStep0 : ajtaiVectorNorm (wStep 0) ≤ B)
    (hv : ∀ i, ajtaiVectorNorm (v i) ≤ B)
    (hcStep : ∀ i, cStep i ∈ 𝒞)
    (hStep : ∀ i, wStep (i + 1) = wStep i + cStep i • v i)
    (β : ℝ) :
    ajtaiVectorNorm (w₁ + c • w₂) ≤ (1 + γ) * B
      ∧ (∀ k n : ℕ, ajtaiVectorNorm (W k n) ≤ (1 + γ) ^ k * B)
      ∧ (∀ k : ℕ, ajtaiVectorNorm (wStep k) ≤ (1 + (k : ℝ) * γ) * B)
      ∧ (∀ k : ℕ, (1 + γ) ^ k * B < β →
        ∀ i ≤ k, ∀ n, ajtaiVectorNorm (W i n) < β)
      ∧ (∀ k : ℕ, (1 + (k : ℝ) * γ) * B < β →
        ∀ i ≤ k, ajtaiVectorNorm (wStep i) < β)

end Cslib.Crypto.Protocols.LatticeFolding

end
