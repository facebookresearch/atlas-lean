# Paintbox coalescence of HIV lineages under symmetric CTL attack

**Paintbox coalescence of HIV lineages under symmetric CTL attack** (Leviyang 2012,
Theorem 3.1, linear escape graph). Let `P` be the parameters of the model: `P.e ≥ 1` attacked
epitopes (`he`), killing rate `P.Δk > 0` at one epitope (`hΔk`), infection rate `P.γ > 1`
(`hγ`, so that the attack-free (pre-attack) equilibrium has `γ - 1 > 0` infected cells per unit of
`E`) and target-cell turnover rate `P.g > 0` (`hg`). Let `n` be the sample size. For a population
scale `E` and a mutation probability `μ`, [`genealogyProb P E μ n Δ`](genealogy-prob.md) is the
probability that `n` cells sampled at complete escape have the partition `Δ` of `Fin n` by common
ancestry at time `0`, the start of CTL attack, in the model started from the
[initial state](initial-state.md): target-cell density `h(0) = 1 / γ`, `⌊E (γ - 1)⌋` cells of class
`𝓔_0`, `⌊μ E⌋` cells of class `𝓔_1` (as `P.e ≥ 1`) and no cells of higher classes, each cell its
own ancestor at time `0`.

Then there is a function `L` on the partitions of `Fin n` such that:

1. (small population limit) for all sequences `E : ℕ → ℕ` and `μ : ℕ → ℝ` with `μ m ≥ 0` for
   every `m`, `E m → ∞`, `μ m → 0`, `μ m * E m → ∞` and `μ m ^ 3 * E m ^ 2 → 0`, the probability
   `genealogyProb P (E m) (μ m) n Δ` tends to `L Δ` for every partition `Δ`;
2. (paintbox approximation) some constant `C` satisfies
   `|L Δ - escapePaintboxLaw A P.e P.Δk n Δ| ≤ C / A` for every `A > 0` and every partition `Δ`,
   where `escapePaintboxLaw A P.e P.Δk n Δ` is the probability that the independent paintboxes
   `Ξ_{A,P.e-2}, …, Ξ_{A,0}`, applied in turn to the partition into singletons, give `Δ`.

## Remarks

The source's claims beyond the statement above. For the full escape graph, whose variants are "every possible combination of epitopes" (Leviyang (2012), arXiv:1108.0686v1, Section 2.1), the source states in Section 3.1.2, just before its Theorem 3.2, which uses the paintboxes $\Xi_{A,i}$ of its Definition 3 in place of those of its Definition 1: "With the adjusted definition of $\Xi_{A,i}$, the statement of Theorem 3.1 now holds for the full escape graph." It explains the adjustment in Section 3.1, before Section 3.1.1: "for the full escape graph, things are more complicated as variants within a variant class affect each others dynamics and hence each others lineages." The source is an unrefereed preprint; its journal version, Bull. Math. Biol. 74 (2012), 1818–1856, is not quoted here.

## Sources

- Leviyang (2012), arXiv:1108.0686v1, Theorem 3.1 and Eq. (3.17), with the model of Section 2 and Definition 1.
