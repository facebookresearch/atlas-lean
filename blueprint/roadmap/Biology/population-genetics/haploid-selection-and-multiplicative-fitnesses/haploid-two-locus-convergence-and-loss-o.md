# Haploid two-locus selection converges, and almost always to a loss of diversity

(Mehta, Panageas and Piliouras 2015, Theorems 4, 12 and 13). Consider the haploid two-locus model
with alleles `i ∈ M` at the first locus and `j ∈ N` at the second (finite types) and haplotype
fitnesses `B i j ∈ [1 - s, 1 + s]` for some `s < 1` (weak selection), in linkage equilibrium: the
allele frequencies evolve by `alleleUpdate B`, `x'ᵢ = xᵢ (B y)ᵢ / xᵀ B y`,
`y'ⱼ = yⱼ (xᵀ B)ⱼ / xᵀ B y`, which is the discrete replicator dynamics `replicatorMap B` of the
coordination game `(B, B)` (`alleleUpdate_eq_replicatorMap`). A pair `w` of allele-frequency
vectors, a point of `Δ_M × Δ_N`, is given as a pair of points of the standard simplices, with
weight vectors `profileVec w`. Then:

1. (convergence) the orbit `t ↦ (alleleUpdate B)^[t] (profileVec w)` of every `w` converges to
   `profileVec r` for some pair `r` of mixed strategies that is a fixed point of the update;
2. (diffeomorphism) the update is injective on `Δ_M × Δ_N`, the range of `profileVec`, every
   point of `Δ_M × Δ_N` is the image of a point of it, and its inverse there is the restriction of
   a map that is smooth on an open set containing `Δ_M × Δ_N` (that the update maps `Δ_M × Δ_N`
   into itself is `replicatorMap_mem_range`, with `alleleUpdate_eq_replicatorMap`);
3. (unstable fixed points are avoided) for every `i₀ ∈ M` and `j₀ ∈ N`, the set of `w` whose orbit
   converges to a fixed point that is not linearly stable (`IsLinearlyStable`: its Jacobian on
   the tangent space of `Δ_M × Δ_N` has an eigenvalue of modulus greater than `1`) has Lebesgue
   measure zero in the affine chart `profileChart i₀ j₀`, which keeps the coordinates other than
   `x_{i₀}` and `y_{j₀}`;
4. (main result) for every `i₀` and `j₀`, the set of `w` whose orbit converges to no weakly
   stable Nash equilibrium of `(B, B)` (`IsWeaklyStable`) has Lebesgue measure zero in the chart
   `profileChart i₀ j₀`;
5. (fixation) if moreover the entries of each row of `B` are pairwise distinct and the entries of
   each column of `B` are pairwise distinct, then for every `i₀` and `j₀` the set of `w` whose orbit
   converges to no pure Nash equilibrium `(eᵢ, eⱼ)` of `(B, B)`, the state in which allele `i` is
   fixed at the first locus and allele `j` at the second, has Lebesgue measure zero in the chart
   `profileChart i₀ j₀`.

The source proves parts 1 and 2 (its Theorem 4) by reducing the update, through its Lemma 3, to
the discrete selection map of a symmetric matrix with positive entries, which by Losert and Akin
(1983) converges pointwise and is a diffeomorphism; part 3 is its Theorem 12 and parts 4 and 5 are
its Theorem 13.
