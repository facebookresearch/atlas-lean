# Ancestral-walk properties of the mutation-weighted reproductive value

Let
`e : Matrix (Fin N) (Fin N) ℝ` be nonnegative, with `N ≥ 1`; in the model, `e i j` is the
probability that the individual at site `i` replaces the one at site `j` in one step. Suppose that
every `d°_i = ∑ⱼ e j i` (`deathProb e i`; in the model, the probability that the individual at
`i` dies) is positive, and let `A = ancestralWalk e`, `z^mut = meanFirstMutationWeight e` and
`π^mut = mutationWeightedReproductiveValue e`. Then:

1. `A` is stochastic: `A i j ≥ 0` and `∑ⱼ A i j = 1`.
2. If some site `k` can propagate its offspring to every site, that is, every site `j` is reached
   from `k` by a chain of replacements of positive probability
   (`Relation.ReflTransGen (fun a b => 0 < e a b) k j`), then `A` has exactly one stationary
   distribution: one `z` with `z ≥ 0`, `∑ᵢ zᵢ = 1` and `zᵢ = ∑ⱼ zⱼ A j i`.
3. For every `z` with `zᵢ = ∑ⱼ zⱼ A j i` for all `i`, the classical reproductive value
   `πᵢ = zᵢ / d°_i` solves `πᵢ = (1 - d°_i) πᵢ + ∑ⱼ e i j πⱼ`.
4. For `0 < u ≤ 1` and all sites `j`, `i`, the series `∑ₜ u (1 - u)ᵗ (Aᵗ) j i` converges to
   `u ((1 - (1 - u) A)⁻¹) j i`.
5. For `0 < u ≤ 1`, every row of `u (1 - (1 - u) A)⁻¹` is a probability distribution: its
   entries are nonnegative and sum to `1`.
6. For `0 < u ≤ 1`, `z^mut u` is a probability distribution: `z^mut u i ≥ 0` and
   `∑ᵢ z^mut u i = 1`.
7. If some site propagates its offspring to every site, as in 2, and `z` is the stationary
   distribution of `A`, then `z^mut u → z` and `π^mut u → (zᵢ / d°_i)ᵢ` as `u → 0⁺`.
8. At `u = 1`, `z^mut 1 i = 1 / N` and `π^mut 1 i = 1 / (N d°_i)`, and `z^mut u → (1 / N)ᵢ`
   and `π^mut u → (1 / (N d°_i))ᵢ` as `u → 1` with `u ≤ 1`.

## Sources

- A. McAvoy and J. Wakeley, *Evaluating the structure-coefficient theorem of evolutionary game theory*, Proc. Natl. Acad. Sci. USA 119 (2022), e2119656119, section "Reproductive value and identity by descent", Eqs. (7) and (8) and the limits stated after them. The propagation hypothesis reads their condition, in the section "Modeling population dynamics", that at least one individual can propagate its offspring throughout the population, as chains of replacements of positive probability. Items 2 and 7 use `MathlibExt.Probability.AbelResolvent`, and the uniqueness in item 2 rests on the maximum principle `Matrix.eq_of_harmonic`; item 4 is the Neumann series `MathlibExt.Economics.InputOutput.hasSum_pow_of_rowSum_lt_one` for `(1 - u) A`.
