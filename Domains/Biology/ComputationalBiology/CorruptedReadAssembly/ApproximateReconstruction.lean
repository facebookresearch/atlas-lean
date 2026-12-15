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

Ganguly, Mossel and Rácz show that a simple sequential assembly algorithm reconstructs a
uniformly random sequence up to edit distance `O(ε n)` from `N` shotgun reads of length
`L = L̄ ln n` each corrupted arbitrarily within edit distance `ε L`, once the reads are long
enough (`L̄` of order `1 / ε`) and numerous enough (`N` of order `N_cov / ε`). The model is that
of `Domains.Biology.ComputationalBiology.CorruptedReadAssembly`: the sequence and the `0`-based
read starts are uniform, the read length is `readLength L̄ n = ⌊L̄ ln n⌋₊`, the coverage number
is `coverageNumber n L δ`, and `IsApproxReconstruction α L N ε C δ A` says that for all large
`n`, with probability at least `1 - δ`, the output of `A n` on the multiset of corrupted reads
is within edit distance `C ε n` of the sequence for every admissible corruption.

## Main results

* `WantedExt.Biology.ComputationalBiology.CorruptedReadAssemblyWanted.approximateReconstruction`
  (Theorems 3.2 and 3.3): (1) there are constants `C` and `C̄` depending only on the alphabet
  size such that for every `ε > 0`, every `L̄ > C̄ / ε`, every `δ > 0` and all numbers of reads
  with `N > N_cov / ε` for all large `n`, an approximate reconstruction algorithm for error rate
  `ε` with approximation factor `C` exists; (2) there is `C̄` depending only on the alphabet size
  such that for every `C > 3` there are `ε₀ > 0` and `C'` depending only on the alphabet size and
  `C` such that for every `ε ∈ (0, ε₀)`, every `L̄ ≥ C̄ / ε`, every `δ > 0` and all numbers of
  reads with `N ≥ C' N_cov / ε` for all large `n`, an approximate reconstruction algorithm for
  error rate `ε` with approximation factor `C` exists.

The constants are functions of `Fintype.card α`, and the alphabet `α` is a finite nonempty type
with decidable equality.

## Implementation notes

The Lean proof derives the reconstruction bound here, using a separately proved
overlapping-window estimate and an adaptive cut. Part (1) holds with `C = 4096` and `C̄ = 1`, and
part (2) with `C̄ = 2`, `C' = 2` and `ε₀ = min (2⁻²⁰) ((C - 3) / (270906 (C + 3)))`. For a
window length `m` and a threshold `τ`, both decoders accept a received read after the current
one when its first `m` letters are within edit distance `τ` of the current read's last `m`
letters. They start from a received read that no received read precedes in this sense and
extend it to the right; the second decoder cuts each accepted read where its prefix is closest
in edit distance to the current read's last `m` letters. The analysis uses dense read starts,
obtained from the coverage number by a second-moment bound, and estimates for separated and for
overlapping windows of a uniform word, obtained by counting letter coincidences. The supporting
declarations are private to the modules of this folder.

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
