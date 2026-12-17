# The look-ahead founder-origin chain and the exact two-locus law at `T - t = 2`

For `n + 1`
ordered biallelic loci with adjacent recombination frequencies `r_l ∈ [0, 1 / 2]`, a diploid founder
generation of
even size `S ≥ 2` mated in consecutive pairs, and `T - t ≥ 2` generations to the gamete-production
generation, the look-ahead simulation samples founder origins along the loci from the Markov chain
with uniform initial distribution `lookaheadInit` and transition kernel `lookaheadTrans` at the
corrected pair-change probability `lookaheadR`: the sampling process `lookaheadPathPMF` has uniform
locus-1 marginals `1 / (2 * S)`, its gap-`l` conditionals are the kernel at
`lookaheadR S (r l) (T - t)`, the kernel is nonnegative and normalized, and the closed form
`lookaheadR` solves the appendix recursion `appendixR`. When `T - t = 2`, `R_l = 0`, and the kernel
at `R = 0` gives the exact two-locus conditional probabilities of the exact founder-origin law
`exactOriginPMF`, whose locus-1 marginal is also `lookaheadInit`.

This chain is a modelling approximation, not the exact law of the founder origin: at `T - t = 2` its
transitions are the exact two-locus conditional probabilities but the founder-origin sequence is not
Markov (at `r_1 = r_2 = 1 / 5`, `P(g_3 = G_{3,1,2} ∣ g_2 = G_{2,1,1}, g_1 = G_{1,1,2}) = 17 / 125`
while `P(g_3 = G_{3,1,2} ∣ g_2 = G_{2,1,1}) = 1 / 10`, with founders zero-indexed in the formal
statement). The exponent `T - t - 2` is the corrected one: the source prints
`T - t`, but its own recursion starts from `R^(2) = 0`.

## Sources

- S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, "Optimizing selection and mating in genomic selection with a look-ahead approach: an operations research framework", G3: Genes|Genomes|Genetics 9 (2019), Methods ("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix proof, https://doi.org/10.1534/g3.118.200842. The source does not prove the counterexample or the exactness of the two-locus conditionals at `T - t = 2`; its Theorem 1 presents (11)–(12) as the distribution of `g`.
