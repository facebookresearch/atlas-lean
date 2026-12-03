# Log-risk score variance and log recurrence-risk ratio behind the proportion explained

For the proportion of familial relative risk explained by a set of variants, let finitely many
variants `i` have independent genotypes under a measure `ν`: the ordered genotype `X_i` has the
offspring law `offspring (Q i)` of random union of gametes of a parental genotype law `Q i` on
`Bool × Bool`, whose counted allele `true` has frequency `p_i` (so `0 ≤ p_i ≤ 1`), and
`G_i = alleleCount X_i ∈ {0, 1, 2}` is its number of copies of `true`. Then:
1. `G_i` has the Hardy–Weinberg law `hweProb p_i = ((1 - p_i)², 2 · p_i · (1 - p_i), p_i²)` and
   variance `2 · p_i · (1 - p_i)`;
2. for effects `β_i`, the log-risk score `∑_i β_i · G_i` (the polygenic score `polygenicScore β`
   of the genotypes when the variants are `Fin M`) has variance
   `∑_i 2 · p_i · (1 - p_i) · β_i²`, and for every finite set `V` of variants
   `∑_{i ∈ V} p_i · (1 - p_i) · β_i²` is half the variance of `∑_{i ∈ V} β_i · G_i`, the
   contribution of `V`;
3. for a parent and child, who share one allele identical by descent (`ibdPairLaw 0 1 0 p_i`), with
   conditionally independent outcomes and risk `e^(b · g)` at `g` counted alleles (any risk
   `c · e^(b · g)` with `c ≠ 0` gives the same ratio, by
   `recurrenceRatio_hweProb_ibdPairLaw_exp`), the log familial relative risk of locus `i`
   is `ln λ_i(b) = ln (logAdditiveRecurrenceRatio 0 1 0 p_i b) = ln E[e^(b · (H + H'))] -
   2 · ln E[e^(b · H)]`, where `E[e^(b · (H + H'))] = ∑_{g,h} J(g, h) · e^(b · (g + h))` for
   `J = ibdPairLaw 0 1 0 p_i` and `E[e^(b · H)] = ∑_g hweProb p_i g · e^(b · g)`; the covariance
   `∑_{g,h} J(g, h) · g · h - (∑_{g,h} J(g, h) · g) · (∑_{g,h} J(g, h) · h)` of the pair's
   genotypes is `p_i · (1 - p_i)`; and `ln λ_i(b) = p_i · (1 - p_i) · b² + O(b³)` as `b → 0`;
4. summed over the loci, `ln ∏_i λ_i(b_i) - Var(∑_i b_i · G_i) / 2 = O(‖b‖³)` as `b → 0`, with
   `‖b‖` the largest `|b_i|`; here `∏_i λ_i(b_i)` is the familial relative risk of the loci
   together under the hypotheses of `familialRelativeRisk_explained_logAdditive` (Risch's product
   formula), so the log of the part of the familial relative risk that the loci carry is half the
   variance of the log-risk score only to second order;
5. the relation is not exact: at one locus with `p = 1/2` and disease probabilities `1/2`, `2/3`,
   `4/5` at `0`, `1`, `2` counted alleles, whose odds `1`, `2`, `4` double per allele, a parent and
   child with conditionally independent outcomes have recurrence-risk ratio `6322/6241`, which is
   less than `exp((ln 2)² / 4) = exp(p · (1 - p) · (ln 2)²)`;
6. two variants that carry the same genotype `Y` (complete linkage disequilibrium), of law
   `offspring Q₀` whose counted allele has frequency `q`, with effects `a`, `b`, give a score
   `a · N + b · N`, where `N = alleleCount Y`, of variance
   `2 · q · (1 - q) · a² + 2 · q · (1 - q) · b² + 4 · q · (1 - q) · a · b`: their two
   contributions `2 · q · (1 - q) · a²` and `2 · q · (1 - q) · b²` do not add up to it unless
   `q · (1 - q) · a · b = 0`.

Here `β_i` and `b` are per-allele log relative risks, as in the frailty scale heritability
`∑_i 2 · p_i · (1 - p_i) · β_i²` of K. Michailidou et al., Nature 551 (2017), Methods, and the
recurrence-risk ratio is N. Risch's, Am. J. Hum. Genet. 46 (1990); the results are derived here.
