# Final size equation for trait-structured epidemics

**Final size equation for trait-structured epidemics** (Bootsma, Chan, Diekmann and Inaba).
With `R₀ = generationGrowth K₀` the Gelfand radius of the next-generation operator on `L¹(Φ)`:

1. `F` is order preserving on bounded measurable real profiles (the bounds ensure the kernel
   integrals are integrable).
2. Every nonnegative solution satisfies `y < 1` pointwise.
3. (Theorem 5.2) If `R₀ < 1`, only the trivial solution `y = 0` exists.
4. (Lemma 5.3) Under (H2), every nontrivial solution is strictly positive on `Ω`.
5. (Theorem 5.4) If `Ω` is compact and (H1), (H2) hold, there is at most one nontrivial solution.
6. (Theorem 5.5) If `Ω` is compact, (H1), (H2) hold and `R₀ > 1`, there is exactly one
   nontrivial solution, bounded away from `0` and `1`.

The background renewal equation for `s(t, x)` and the infectivity `A(τ, x, ξ)` are not
formalized: the statement takes the integrated kernel `k₀` as primitive. Joint measurability
and boundedness of `k₀`, and boundedness of the profiles in item 1, are the source's standing
regularity (Section 2), ensuring the kernel integrals are well defined. `IsProbabilityMeasure`
forces `Ω` nonempty.

## Sources

- M. Bootsma, D. Chan, O. Diekmann and H. Inaba, "The effect of host population heterogeneity on epidemic outbreaks", Mathematics in Applied Sciences and Engineering 5 (2024), 1–35, https://doi.org/10.5206/mase/16718; arXiv:2308.06593v2, Lemma 5.1 (items 1–2), Theorem 5.2 (item 3), Lemma 5.3 (item 4), Theorems 5.4 and 5.5 (items 5–6).
