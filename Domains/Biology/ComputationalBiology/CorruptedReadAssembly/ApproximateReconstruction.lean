/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.ComputationalBiology.CorruptedReadAssembly
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.ConstantFactor
import all Domains.Biology.ComputationalBiology.CorruptedReadAssembly.FactorNearThree

/-!
# Approximate reconstruction from reads with bounded edit errors

This module proves the reconstruction theorem of Ganguly, Mossel and Rácz in the model of
`Domains.Biology.ComputationalBiology.CorruptedReadAssembly`. There a uniform word of length `n`
is sampled by `N` reads of length `readLength L̄ n = ⌊L̄ ln n⌋₊` at uniform starting positions, an
adversary may replace each read by any word within edit distance `ε` times the read length, and
`IsApproxReconstruction α L N ε C δ A` requires that, for all large `n`, the outcomes on which the
decoder `A n` maps every admissible multiset of received reads to a word within edit distance
`C ε n` of the sequence have probability at least `1 - δ`.

## Main results

* `WantedExt.Biology.ComputationalBiology.CorruptedReadAssemblyWanted.approximateReconstruction`
  (Theorems 3.2 and 3.3) has two conjuncts. The first fixes, as functions of the alphabet size, a
  factor `C` and a constant `C̄`; for every error rate `ε > 0` and every `δ > 0` it gives a
  decoder satisfying `IsApproxReconstruction` with factor `C` once `L̄ > C̄ / ε` and the number of
  reads eventually exceeds `N_cov / ε`, where `N_cov` is `coverageNumber`. The second fixes one
  function `C̄` of the alphabet size and lets the factor be any `C > 3`: for each such `C` it gives
  a positive threshold `ε₀` and a multiplier `C'`, both functions of the alphabet size, such that
  every error rate below `ε₀` and every `δ > 0` admit a decoder with factor `C` once `L̄ ≥ C̄ / ε`
  and the number of reads is eventually at least `C' N_cov / ε`.

The constants depend on the alphabet only through `Fintype.card α`; the alphabet `α` is a finite
nonempty type with decidable equality.

## Implementation notes

The Lean proof derives the reconstruction bound here, using a separately proved
overlapping-window estimate and an adaptive cut. Part (1) holds with `C = 4096` and `C̄ = 1`, and
part (2) with `C̄ = 2`, `C' = 2` and `ε₀ = min (2⁻²⁰) ((C - 3) / (270906 (C + 3)))`. Both
decoders work with a window length `m` and a threshold `τ`: a received read may follow the
current one when its first `m` letters lie within edit distance `τ` of the current read's last
`m` letters. Each decoder begins with a received read that no received read may precede in this
sense and keeps appending accepted reads on the right; the second one cuts every accepted read at
the prefix closest in edit distance to the current read's last `m` letters. The analysis uses
dense read starts, obtained from the coverage number by a second-moment bound, and estimates for
separated and for overlapping windows of a uniform word, obtained by counting letter
coincidences. The supporting declarations are private to the modules of this folder.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 3 (Theorems 3.2 and 3.3), proved in Section 4.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.CorruptedReadAssemblyWanted

open Domains.Biology.ComputationalBiology.CorruptedReadAssembly Filter

universe u

/-- **Approximate reconstruction from reads with bounded edit errors** (Ganguly, Mossel and
Rácz, Theorems 3.2 and 3.3). Read lengths are `readLength L̄ n = ⌊L̄ ln n⌋₊`, and constants are
functions of the size `Fintype.card α` of a finite nonempty alphabet `α` with decidable
equality.

1. There are constants `C` and `C̄` such that for every alphabet `α`, every `ε > 0`, every
   `L̄ > C̄ / ε`, every `δ > 0` and every sequence `N` of numbers of reads with
   `coverageNumber n (readLength L̄ n) δ / ε < N n` for all large `n`, some algorithm is an
   approximate reconstruction algorithm for error rate `ε` with approximation factor `C` and
   failure probability `δ`.
2. There is a constant `C̄` such that for every `C > 3` there are constants `ε₀` and `C'` such
   that for every alphabet `α` we have `ε₀ > 0` and, for every `ε` with `0 < ε < ε₀`, every
   `L̄ ≥ C̄ / ε`, every `δ > 0` and every sequence `N` of numbers of reads with
   `C' * coverageNumber n (readLength L̄ n) δ / ε ≤ N n` for all large `n`, some algorithm is
   an approximate reconstruction algorithm for error rate `ε` with approximation factor `C`
   and failure probability `δ`.

Source: S. Ganguly, E. Mossel and M. Z. Rácz, "Sequence assembly from corrupted shotgun reads",
arXiv:1601.07086 (2016), Section 3, Theorems 3.2 and 3.3, proved in Section 4. -/
public theorem approximateReconstruction :
    (∃ C Cbar : ℕ → ℝ, ∀ (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α], ∀ ε : ℝ,
      0 < ε → ∀ Lbar : ℝ, Cbar (Fintype.card α) / ε < Lbar → ∀ δ : ℝ, 0 < δ → ∀ N : ℕ → ℕ,
      (∀ᶠ n in atTop, (coverageNumber n (readLength Lbar n) δ : ℝ) / ε < N n) →
      ∃ A, IsApproxReconstruction α (readLength Lbar) N ε (C (Fintype.card α)) δ A) ∧
    (∃ Cbar : ℕ → ℝ, ∀ C : ℝ, 3 < C → ∃ ε₀ C' : ℕ → ℝ,
      ∀ (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α],
      0 < ε₀ (Fintype.card α) ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ (Fintype.card α) →
      ∀ Lbar : ℝ, Cbar (Fintype.card α) / ε ≤ Lbar → ∀ δ : ℝ, 0 < δ → ∀ N : ℕ → ℕ,
      (∀ᶠ n in atTop,
        C' (Fintype.card α) * (coverageNumber n (readLength Lbar n) δ : ℝ) / ε ≤ N n) →
      ∃ A, IsApproxReconstruction α (readLength Lbar) N ε C δ A) :=
  ⟨approximateReconstruction_constantFactor, approximateReconstruction_nearThree⟩

end WantedExt.Biology.ComputationalBiology.CorruptedReadAssemblyWanted
