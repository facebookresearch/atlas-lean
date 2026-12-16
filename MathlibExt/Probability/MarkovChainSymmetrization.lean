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

/-- **Backward chain.** For a real vector $\pi$ and a real matrix $P$ on the same index set, define
$R_{ij}=\pi_jP_{ji}/\pi_i$. Division by zero is zero, so row $i$ is zero when $\pi_i=0$.

Source: introduced here for the backward kernel of Keck, Barry, Doeller and Jost (2025), e1013056,
§4.2, (37)–(43), for a finite chain sampled in its stationary distribution. -/
noncomputable def timeReversal (π : ι → ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun s s' => π s' * P s' s / π s

/-- **Time reversal and symmetrization of a Markov chain.** Let $P$ be a real row-stochastic matrix
on a finite state space $I$, and let $\pi$ be a positive probability row vector with $\pi P=\pi$.
Write $D=\operatorname{diag}(\pi)$, $R_{ij}=\pi_jP_{ji}/\pi_i$, and $B(x,y)=x^\top D y$.

1. $R=D^{-1}P^\top D$.
2. Let $X,Y$ map a measure space with measure $\mu$ into $I$, with measurable fibres and
   $\mu(X=a,Y=b)=\pi_aP_{ab}$ for all $a,b$. Then $\mu(X=j\mid Y=i)=R_{ij}$ for all $i,j$.
   The measure space here is in the same universe as the state space.
3. $R$ is row-stochastic and $\pi R=\pi$.
4. For any real matrix $A$ on $I$, $B(Ax,y)=B(x,Py)$ for all real vectors $x,y$ iff $A=R$.
5. $R=P$ iff $\pi_iP_{ij}=\pi_jP_{ji}$ for all $i,j$.
6. For $\alpha,\beta\ge0$ with $\alpha+\beta>0$, let $M=(\alpha P+\beta R)/(\alpha+\beta)$.
   Then $M$ is row-stochastic and $\pi M=\pi$.
7. With $S=(P+R)/2$, $\pi_iS_{ij}=\pi_jS_{ji}$ for all $i,j$ and $B(Sx,y)=B(x,Sy)$ for all $x,y$.

Source: Keck, Barry, Doeller and Jost, PLOS Comput. Biol. 21 (2025), e1013056, §4.2, (39)–(48),
for stationary sampling. The entry convention follows (43); (42) prints the reciprocal weight ratio.
Section 2.4, (19), gives the mixture; its stochasticity and stationarity are derived here. -/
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
