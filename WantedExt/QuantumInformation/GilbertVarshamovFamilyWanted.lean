/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.LinearCode
public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace MathlibExt.QuantumInformation.GilbertVarshamovFamilyWanted

open scoped BigOperators
open Cslib.CodingTheory

open Classical in
/-- The greedy Gilbert–Varshamov lemma for a nonempty finite family of binary linear codes:
if every member has dimension `k ≥ 1`, each nonzero ambient vector belongs to exactly `W`
members, and `∑ j ∈ Finset.Ico 1 d, n.choose j < (2^n - 1)/(2^k - 1)`, some member has
minimum distance at least `d`. The strict criterion is cross-multiplied in natural numbers;
`k ≥ 1` makes the denominator positive. Finiteness is explicit in the `Finset` model.

For `0 < δ < 1/2` and `0 < r < 1 - H₂(δ)`, every such family of dimension `⌊r n⌋₊`
contains a member of minimum distance at least `⌈δ n⌉₊` for all sufficiently large `n`,
with a threshold independent of the family and `W`. Here `H₂(δ) = Real.binEntropy δ / Real.log 2`.

Source: A. R. Calderbank and P. W. Shor, *Good quantum error-correcting codes exist*,
Phys. Rev. A 54 (1996), 1098–1105, arXiv:quant-ph/9512032, Section V, Lemma 3 and
equations (23)–(26). Statement adapted from
`Cslib.CodingTheory.GilbertVarshamov.exists_le_minDist_of_uniform_family`. -/
public theorem_wanted exists_le_minDist_of_uniform_family :
    (∀ (n k d W : ℕ) (F : Finset (LinearCode (ZMod 2) (Fin n)))
      (hF : F.Nonempty) (hk : 1 ≤ k)
      (hDim : ∀ C ∈ F, Module.finrank (ZMod 2) C = k)
      (hUniform : ∀ v : Fin n → ZMod 2, v ≠ 0 → (F.filter fun C ↦ v ∈ C).card = W)
      (hSmall : (∑ j ∈ Finset.Ico 1 d, n.choose j) * (2 ^ k - 1) < 2 ^ n - 1),
      ∃ C ∈ F, (d : ℕ∞) ≤ C.minDist) ∧
    (∀ (δ r : ℝ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (hr₀ : 0 < r)
      (hr : r < 1 - Real.binEntropy δ / Real.log 2),
      ∃ N : ℕ, ∀ (n : ℕ) (hn : N ≤ n)
        (F : Finset (LinearCode (ZMod 2) (Fin n))) (W : ℕ)
        (hF : F.Nonempty) (hDim : ∀ C ∈ F, Module.finrank (ZMod 2) C = ⌊r * n⌋₊)
        (hUniform : ∀ v : Fin n → ZMod 2, v ≠ 0 → (F.filter fun C ↦ v ∈ C).card = W),
        ∃ C ∈ F, (⌈δ * n⌉₊ : ℕ∞) ≤ C.minDist)

end MathlibExt.QuantumInformation.GilbertVarshamovFamilyWanted
