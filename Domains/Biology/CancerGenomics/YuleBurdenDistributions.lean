/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.YuleMutationalBurden

/-!
# Division and mutational burden distributions of the discrete Yule process

A tumour grows from one mutation-free progenitor cell. At each step `j` one of the `j + 1`
living cells is chosen uniformly at random and divides (pure birth); each of the two daughters
inherits the mutations of its mother and acquires a `Poisson(μ)` number of new, distinct
mutations. The model is `Domains.Biology.CancerGenomics.YuleMutationalBurden.IsYuleModel`, on a
measure `P` with choices `C j : Ω → Fin (j + 1)` and mutation counts `U (j, b) : Ω → ℕ`: every
`C j` and `U s` is measurable, every `C j` is uniform on `Fin (j + 1)`, every `U s` has law
`Poisson(μ)`, the choices are mutually independent, the mutation counts are mutually independent,
and the family of choices is independent of the family of mutation counts.

This module collects, in one statement, the expected division distribution and the expected
single-cell mutational burden distribution after `i` steps found by Morison, Stark and Huang.

## Main results

* `division_and_burden_distributions`: for every `i`, `E[D_{ℓ,i}] = [i, ℓ] 2^ℓ / i!` for every
  `ℓ`, and `E[B_{k,i}] = ∑_{ℓ = 0}^{i} [i, ℓ] 2^ℓ / i! · e^{-ℓμ} (ℓμ)^k / k!` for every `k`.

## References

* C. Morison, D. Stark and W. Huang, *Single-cell mutational burden distributions in
  birth–death processes*, PLOS Comput. Biol. 21(7) (2025), e1013241,
  <https://doi.org/10.1371/journal.pcbi.1013241>: Eqs. (5) and (9). Preprint
  arXiv:2309.06355v3, <https://doi.org/10.48550/arXiv.2309.06355>: Results, Eqs. (6) and (10).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.YuleMutationalBurden

open MeasureTheory Finset
open scoped NNReal

/-- **Expected division and mutational burden distributions of the discrete-time Yule
process.** Let `P` be a measure on `Ω`, `μ : ℝ≥0` the mutational mean, `C j : Ω → Fin (j + 1)`
the index of the cell that divides at step `j`, and `U (j, b) : Ω → ℕ` the number of new mutations
of daughter `b` of that division. Assume that every `C j` and every `U s` is measurable, that
`P.real (C j ⁻¹' {a}) = 1 / (j + 1)` for every `j` and `a`, that the `C j` are mutually
independent, that every `U s` has law `Poisson(μ)`, that the `U s` are mutually independent, and
that the family `(C j)_j` is independent of the family `(U s)_s` (`IsYuleModel P μ C U`). Then for
every number of steps `i`, with `[i, ℓ] = Nat.stirlingFirst i ℓ`:

* for every `ℓ`, the expected number of cells with `ℓ` divisions is `[i, ℓ] 2^ℓ / i!`;
* for every `k`, the expected number of cells carrying `k` mutations is
  `∑_{ℓ = 0}^{i} [i, ℓ] 2^ℓ / i! · e^{-ℓμ} (ℓμ)^k / k!`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Eqs. (5)
and (9) (preprint arXiv:2309.06355v3, Results, Eqs. (6) and (10)). -/
theorem division_and_burden_distributions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ≥0} {C : (j : ℕ) → Ω → Fin (j + 1)} {U : ℕ × Fin 2 → Ω → ℕ}
    (h : IsYuleModel P μ C U) (i : ℕ) :
    (∀ ℓ, ∫ ω, (divisionCount (lineage i fun j => C j ω) ℓ : ℝ) ∂P =
        Nat.stirlingFirst i ℓ * 2 ^ ℓ / i.factorial) ∧
      ∀ k, ∫ ω, (burdenCount (fun s => U s ω) (lineage i fun j => C j ω) k : ℝ) ∂P =
        ∑ ℓ ∈ range (i + 1), Nat.stirlingFirst i ℓ * 2 ^ ℓ / i.factorial *
          (Real.exp (-(ℓ * μ)) * (ℓ * μ) ^ k / k.factorial) :=
  ⟨h.expected_divisionCount i, h.expected_burdenCount i⟩

end Domains.Biology.CancerGenomics.YuleMutationalBurden
