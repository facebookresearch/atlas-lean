# Pairwise mutation counts from an integrable coalescence time

Let $T$ be a measurable nonnegative coalescence time of finite mean on a
probability space and $\theta\ge 0$. Suppose the difference count $D$
given $T$ is Poisson with mean $\theta T$: the pair is almost everywhere
measurable and its law is the composition-product of the law of $T$ with
this Poisson kernel. Then $D$ is integrable, $\mathbb E[D\mid T]=\theta T$
almost surely and $\mathbb E D=\theta\,\mathbb E T$. If $\theta=0$ or
$T=0$ almost surely, there are almost surely no differences.

## Idea

The two sampled lineages each run for time $T$ at mutation rate
$\theta/2$. Under infinite-sites marking, a mutation on either lineage
adds one difference. Independent Poisson marking given the genealogy
supplies the count law; a law for the total alone does not specify how
mutations are allocated to the two branches.

For a [unit-rate Kingman pair](../../site-frequency-spectrum/pairwise-differences-under-poisson-mutation/integral-pair-diff-kingman-tree-mutation.md)
the mean difference count is $\theta$. For a pair sampled within one of
$d\ge 2$ unit-size demes in the [symmetric island model](../rate.md),
[positive migration](../within-time.md) gives mean coalescence time $d$
and mean count $\theta d$. With no migration the within-deme means are
$1$ and $\theta$, respectively.

Identifying the expected count with [mean heterozygosity](../../../population-structure/f-statistics/coalescence-times-f-statistics-and-pca/mean-het.md)
in a [population model for $f$-statistics](../../../population-structure/f-statistics/coalescence-times-f-statistics-and-pca/coalescent-model.md)
is a separate problem. It requires a sampling rule, square-integrable
population allele frequencies, a measure on sites and a proof that the
resulting heterozygosity integral equals the expected count.

## Statements

- [Mean pairwise differences from an integrable coalescence time](mean-differences.md)
- [From two marked branches to the conditional law of the pair count](branch-law.md)

## Sources

- For the within-deme means, `Domains.Biology.PopulationGenetics.StructuredCoalescentPath`, `lintegral_coalescenceTime_same` and `lintegral_coalescenceTime_same_zero`.
- Background only: M. Slatkin, *Inbreeding coefficients and coalescence times*, Genetical Research 58 (1991), 167–175, <https://doi.org/10.1017/S0016672300029827> (not read; unverified).
