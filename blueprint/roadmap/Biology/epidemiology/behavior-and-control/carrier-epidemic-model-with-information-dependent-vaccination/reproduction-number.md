# Invariant region, disease-free equilibrium and basic reproduction number of the carrier model with information-dependent vaccination

**Invariant region, disease-free equilibrium and basic reproduction number of the carrier model
with information-dependent vaccination.** Let the parameters `p` be admissible
(`Parameters.IsAdmissible`: every parameter positive and `ε ≥ 1`), and write `Ñ = Λ / μ`,
`N = S + V + C + I + R` for the total population (`totalPopulation`), `Ω` for the region
`feasibleRegion p`, `E₀ = (S₀, V₀, 0, 0, 0, 0)` for the disease-free equilibrium `dfe p`,
`ℱ = (λ S, 0)` for the new infections (`newInfections`) and
`𝒱 = ((σ + δ + μ) C, -σ C + (ρ + μ + d) I)` for the other transfers (`transfers`) in the infected
compartments `(C, I)`, `F = (β μ / (μ + ν₀)) [[ε, 1], [0, 0]]` (`newInfectionMatrix`) and
`V = [[σ + δ + μ, 0], [-σ, ρ + μ + d]]` (`transferMatrix`). Then:

1. the memory kernel `s ↦ a e^{-a s}` of the information index has total weight `1` and mean
   `1 / a` on `(0, ∞)`;
2. (linear chain trick) for every continuous bounded prevalence history `I`, the information index
   `M(t) = ∫_{-∞}^t k I(τ) a e^{-a (t - τ)} dτ` (`informationIndex`) satisfies `M' = a (k I - M)`,
   the last equation of the model (`field`);
3. `Ω` is positively invariant: a solution on `[0, T]`, with two-sided derivatives at every
   `t ∈ [0, T]`, that starts in `Ω` stays in `Ω`;
4. `Ω` attracts every solution on `[0, ∞)`, with two-sided derivatives at every `t ≥ 0`, that
   starts with nonnegative compartments and index and `N > 0`: for every `η > 0`, eventually every
   compartment and the index are nonnegative, `M ≤ k Ñ + η` and `Ñ μ / (μ + d) - η ≤ N ≤ Ñ + η`;
5. the equilibria with no carriers and no infectious individuals are exactly `E₀`;
6. the infected components of the vector field are `C' = ℱ₁ - 𝒱₁` and `I' = ℱ₂ - 𝒱₂`; `F` and `V`
   are the Jacobians of `ℱ` and `𝒱` in `(C, I)` at `E₀`; `F` is entrywise nonnegative and `V` is a
   nonsingular M-matrix;
7. the basic reproduction number, the spectral radius of the next-generation matrix `F V⁻¹`
   (`NextGenerationMatrix.R0`), is `R₀ = β μ / ((μ + ν₀) (σ + δ + μ)) * (ε + σ / (ρ + μ + d))`
   (`R0`).

None of `E₀`, `ℱ`, `𝒱`, `F`, `V` and `R₀` involves the behavioural parameters `b`, `k` and `a`.

## Sources

- B. Buonomo, A. d'Onofrio, S. M. Kassa and Y. H. Workineh, *Modeling the effects of information-dependent vaccination behavior on meningitis transmission*, Math. Methods Appl. Sci. 45 (2022) 732–748 (preprint arXiv:2005.11823): the model (10), with the information index (4), the information (8), the memory kernel (9) and the linear chain trick (Section 2); Proposition 1 and its proof, the disease-free equilibrium (13), the next-generation computation of `R₀` and (14) (Section 3), after P. van den Driessche and J. Watmough, Math. Biosci. 180 (2002) 29–48; and Remark 1, that `R₀` does not depend on the behavioural parameters. The source states `Ω` as positively invariant and absorbing, and its proof bounds `lim sup N` and `lim inf N`; item 4 is this attraction. Item 5 reads the source's disease-free equilibrium as the only equilibrium with `C = I = 0`.
