/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChainTimeReversal

/-!
# Time-reversal symmetrization of a Markov chain

For a row-stochastic matrix `P` with a stationary probability vector `π > 0`, the backward chain
`P^b s s' = π s' * P s' s / π s` is the law of the earlier of two consecutive states of the chain
started from `π`, given the later one. It is `diag(π)⁻¹ Pᵀ diag(π)`, row-stochastic with stationary
vector `π`, the adjoint of `P` for `⟨x, y⟩_π = xᵀ diag(π) y`, and equal to `P` exactly under
detailed balance. The mixtures of `P` and `P^b` are row-stochastic with stationary vector `π`, and
`(P + P^b) / 2` is self-adjoint and in detailed balance with `π`.

## Main definitions

* `ProbabilityTheory.timeReversal`: the backward chain.

## Main results

* `ProbabilityTheory.timeReversal_symmetrization`: **Time reversal and symmetrization of a Markov
  chain**.

## Implementation notes

`timeReversal π P` is defined for any `π` and `P`, a division by zero giving `0`. The theorem
assumes a positive stationary probability vector, as an irreducible finite chain has, rather than
irreducibility; its second item takes measure spaces in the universe of the states. It combines
the results of `MathlibExt.Probability.MarkovChainTimeReversal`.

## References

* J. Keck, C. Barry, C. F. Doeller and J. Jost, "Impact of symmetry in local learning rules on
  predictive neural representations and generalization in spatial navigation", PLoS Comput. Biol.
  21 (2025) e1013056: Section 2.4, Eq. (19); Section 4.2, Eqs. (37)–(48).
-/

@[expose] public section

open Matrix MeasureTheory

namespace ProbabilityTheory

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **Backward chain.** For a vector `π` on a type `ι` and a real matrix `P` on `ι`, the matrix

`P^b s s' = π s' * P s' s / π s`,

with `x / 0` read as `0`, so the row of a state `s` with `π s = 0` is zero.

Source: introduced here, for the backward transition matrix of J. Keck, C. Barry, C. F. Doeller and
J. Jost, PLoS Comput. Biol. 21 (2025) e1013056 (Section 4.2, Eqs. (39)–(43)), which is stated
there for the transition matrix `P` of a finite Markov chain in its stationary distribution `π`
(Eqs. (37) and (38)). -/
noncomputable def timeReversal (π : ι → ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun s s' => π s' * P s' s / π s

/-- **Time reversal and symmetrization of a Markov chain.** Let `P` be a row-stochastic matrix on
a finite type `ι`, and `π` a probability vector with positive entries such that `π ᵥ* P = π`;
write `P^b` for the backward chain and `⟨x, y⟩_π = xᵀ diag(π) y`. Then:

1. `P^b = diag(π)⁻¹ Pᵀ diag(π)`;
2. for maps `X` and `Y` from a measure space to `ι` with measurable fibres and
   `μ(X = a, Y = b) = π a * P a b` for all `a` and `b`, `μ(X = s' | Y = s) = P^b s s'`;
3. `P^b` is row-stochastic and `π ᵥ* P^b = π`;
4. a real matrix `A` satisfies `⟨A x, y⟩_π = ⟨x, P y⟩_π` for all `x` and `y` if and only if
   `A = P^b`;
5. `P^b = P` if and only if `π s * P s s' = π s' * P s' s` for all `s` and `s'`;
6. for all real `α ≥ 0` and `β ≥ 0` with `α + β > 0`, the matrix
   `(α / (α + β)) • P + (β / (α + β)) • P^b` is row-stochastic and fixes `π`;
7. `S = (1 / 2) • (P + P^b)` satisfies `π s * S s s' = π s' * S s' s` for all `s` and `s'`, and
   `⟨S x, y⟩_π = ⟨x, S y⟩_π` for all `x` and `y`.

The source's version: Keck, Barry, Doeller and Jost take a finite chain with a unique stationary
distribution, write Eq. (42) as `p(S₁ = s | S₀ = s') π(s) / π(s')`, and give Eq. (19) with no
condition on `α` and `β`.

Source: J. Keck, C. Barry, C. F. Doeller and J. Jost, "Impact of symmetry in local learning rules
on predictive neural representations and generalization in spatial navigation", PLoS Comput. Biol.
21 (2025) e1013056, read in its published version: Section 4.2, Eq. (43) for item 1, Eqs. (39)–(41)
for item 2, the sentence after Eq. (43) for item 3, Eqs. (46)–(47) for item 4, Eq. (44) for
item 5, and Eqs. (45) and (48) for item 7; Section 2.4, Eq. (19), for the matrix of item 6.
Derived here: item 6. -/
theorem timeReversal_symmetrization {P : Matrix ι ι ℝ} {π : ι → ℝ} (hP : P ∈ rowStochastic ℝ ι)
    (hπ : (∀ i, 0 < π i) ∧ ∑ i, π i = 1) (hstat : π ᵥ* P = π) :
    timeReversal π P = (diagonal π)⁻¹ * Pᵀ * diagonal π ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ι),
      (∀ a, MeasurableSet (X ⁻¹' {a})) → (∀ b, MeasurableSet (Y ⁻¹' {b})) →
      (∀ a b, μ (X ⁻¹' {a} ∩ Y ⁻¹' {b}) = ENNReal.ofReal (π a * P a b)) →
      ∀ s s', (μ[X ⁻¹' {s'} | Y ⁻¹' {s}]).toReal = timeReversal π P s s') ∧
    (timeReversal π P ∈ rowStochastic ℝ ι ∧ π ᵥ* timeReversal π P = π) ∧
    (∀ A : Matrix ι ι ℝ, (∀ x y : ι → ℝ,
      (A *ᵥ x) ⬝ᵥ (diagonal π *ᵥ y) = x ⬝ᵥ (diagonal π *ᵥ (P *ᵥ y))) ↔ A = timeReversal π P) ∧
    (timeReversal π P = P ↔ ∀ s s', π s * P s s' = π s' * P s' s) ∧
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 0 < α + β →
      (α / (α + β)) • P + (β / (α + β)) • timeReversal π P ∈ rowStochastic ℝ ι ∧
        π ᵥ* ((α / (α + β)) • P + (β / (α + β)) • timeReversal π P) = π) ∧
    ((∀ s s', π s * ((1 / 2 : ℝ) • (P + timeReversal π P)) s s' =
        π s' * ((1 / 2 : ℝ) • (P + timeReversal π P)) s' s) ∧
      ∀ x y : ι → ℝ, (((1 / 2 : ℝ) • (P + timeReversal π P)) *ᵥ x) ⬝ᵥ (diagonal π *ᵥ y) =
        x ⬝ᵥ (diagonal π *ᵥ (((1 / 2 : ℝ) • (P + timeReversal π P)) *ᵥ y))) := by
  have hne : ∀ i, π i ≠ 0 := fun i => (hπ.1 i).ne'
  have hrow := (mem_rowStochastic_iff_sum.1 hP).2
  obtain ⟨hstoch, hiff⟩ := timeReversal_of_vecMul_eq_self_of_pos hP hπ hstat
  have hfix : π ᵥ* timeReversal π P = π := vecMul_timeReversal hne hrow
  -- the symmetrized chain is in detailed balance with `π`
  have hdb : ∀ s s', π s * ((1 / 2 : ℝ) • (P + timeReversal π P)) s s' =
      π s' * ((1 / 2 : ℝ) • (P + timeReversal π P)) s' s := fun s s' => by
    change π s * ((1 / 2 : ℝ) * (P s s' + π s' * P s' s / π s)) =
      π s' * ((1 / 2 : ℝ) * (P s' s + π s * P s s' / π s'))
    have := hne s
    have := hne s'
    field_simp
    ring
  refine ⟨timeReversal_eq_inv_diagonal_mul hne P,
    fun μ X Y hX hY hlaw s s' => cond_preimage_eq_timeReversal hπ.1
      (fun i j => (mem_rowStochastic_iff_sum.1 hP).1 i j) hstat hX hY hlaw s' s,
    ⟨hstoch, hfix⟩, fun A => adjoint_iff_eq_timeReversal hne A P, hiff,
    fun α β hα hβ hαβ => ⟨convex_rowStochastic hP hstoch (div_nonneg hα hαβ.le)
      (div_nonneg hβ hαβ.le) (by field_simp), ?_⟩, hdb,
    (selfAdjoint_iff_detailedBalance hne _).2 hdb⟩
  rw [vecMul_add, vecMul_smul, vecMul_smul, hstat, hfix, ← add_smul, ← add_div,
    div_self hαβ.ne', one_smul]

end ProbabilityTheory
