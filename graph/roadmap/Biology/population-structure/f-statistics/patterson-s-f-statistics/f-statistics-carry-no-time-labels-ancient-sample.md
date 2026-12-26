# f-statistics carry no sampling times

In a [drift model](drift-model.md) with [binary loadings](has-binary-loadings.md), let $S$ be a sample taken at an internal node $v$, with lineage $L_S$, and let $S'$ be a present-day population
whose lineage is $L_S \cup \{e'\}$ for a new pendant edge $e'$ below $v$, on the lineage of no other population, of drift length
$\ell_{e'} = 0$ (so its drift increment vanishes almost everywhere). Then $f_2(S, Y) = f_2(S', Y)$ for every population $Y$,
so every $f_3$ and $f_4$ involving $S$ equals the corresponding statistic with $S'$, since by [the symmetric-difference formula](f2-eq-sum-symm-diff.md) $e'$ contributes
$\ell_{e'} = 0$. The drift model has no time coordinate, so sampling times are not identified by f-statistics and must enter as
external constraints. With $\ell_{e'} = \ell > 0$ instead, $f_2(S', Y) = f_2(S, Y) + \ell$ for every $Y \ne S'$, and $f_2(S, S') = \ell$; the two models are then
not f-equivalent without changing other lengths. For instance, with two further populations $Y$ and $Z$, $f_2(S', Y) - f_2(S, Y) = f_2(S', Z) - f_2(S, Z) = f_2(S, S') = \ell$.

## Depends on

- [Admixture-graph drift model](drift-model.md)
- [Binary loadings of a drift model](has-binary-loadings.md)
- [Lineage of a population in the drift model](lineage.md)
- [Allele frequency of a population in the drift model](freq.md)
- [f2 statistic](f2.md)
- [f3 statistic](f3.md)
- [f4 statistic](f4.md)

## Proof depends on

- [f2 as a symmetric-difference drift length under binary loadings](f2-eq-sum-symm-diff.md)
- [f2 of a population with itself is zero](f2-self.md)
- [Symmetry of the f2 statistic](f2-comm.md)
- [Population frequencies are square integrable](mem-lp-freq.md)
- [f3 in terms of f2](f3-eq-f2.md)
- [f4 in terms of f2](f4-eq-f2.md)

## Sources

- N. Patterson et al., "Ancient admixture in human history", Genetics 192 (2012), 1065–1093, <https://doi.org/10.1534/genetics.112.145037>. The statement is derived above.
- ATLAS, `library/Domains/Biology/PopulationGenetics/FStatistics.lean` at `7498ee4815af`,
  `DriftModel.f2_eq_sum_symmDiff`, `f2_self`, `f2_comm`, `DriftModel.memLp_freq`, `f3_eq_f2` and `f4_eq_f2`,
  for the identities and square integrability used in the derivation.
