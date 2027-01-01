# Observed IBD block lengths with missed blocks and length errors

Consider a pair of haploid genomes over a region of genetic length $\gamma > 0$ Morgans, and let $\mu$ be the law of the time $t > 0$, in generations, to their most recent common
ancestor at a fixed site, with a finite mean $\int t\, \mu(dt)$. If the ends of chromosomes are neglected, the expected number of blocks shared identical by descent with a length in $[u, v]$, in Morgans, is
$\int_u^v n_\mu(\ell)\, d\ell$ with the **true block density**, whose integral over all lengths is $2 \gamma \int t\, \mu(dt) < \infty$,

$$
n_\mu(\ell) = \gamma \int_{(0, \infty)} (2t)^2 e^{-2 t \ell}\, \mu(dt) \qquad (\ell > 0) .
$$

This is $\gamma$ times the density of the length of the block that covers a fixed site, divided by the length, for the law of that length on
[Expected IBD sharing from coalescence times and Erlang segment lengths](../../../structured-coalescent/ibd-sharing-under-migration/expected-ibd-sharing-from-coalescence-times-and-erlang-segment-lengths.md).

Detection is described by three functions: $c(\ell) \in [0, 1]$, the probability that a block of length $\ell$ is detected; $r(\ell, y) \ge 0$ with $\int_0^\infty r(\ell, y)\, dy = 1$, the
density of the reported length $y$ of a detected block of length $\ell$; and an integrable $b(y) \ge 0$, the density of the falsely reported blocks. All are measurable. The **observed block density** is

$$
m_\mu(y) = b(y) + \int_0^\infty n_\mu(\ell)\, c(\ell)\, r(\ell, y)\, d\ell .
$$

For disjoint length bins $B_1, \dots, B_k$, the numbers $N_1, \dots, N_k$ of reported blocks in the bins are modelled as independent Poisson variables with the means $\int_{B_i} m_\mu(y)\, dy$. The inverse problem is to
estimate $\mu$ from $N_1, \dots, N_k$.

## Depends on

- [Expected IBD sharing from coalescence times and Erlang segment lengths](../../../structured-coalescent/ibd-sharing-under-migration/expected-ibd-sharing-from-coalescence-times-and-erlang-segment-lengths.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Ralph and Coop model detection by a length-dependent probability of missing a block and an exponential law for the error in the length, and treat
the recovery of the ancestry times from block counts as an ill-conditioned inverse problem whose estimates need a penalty (not read; unverified).

## Expansion

A good expansion adds the correction for the ends of chromosomes, and special choices of $c$ and $r$ with their sources.

## Sources

- The model in this general form is defined here.
- P. Ralph and G. Coop, The geography of recent genetic ancestry across Europe, PLoS Biol. 11 (2013), e1001555, Methods. <https://doi.org/10.1371/journal.pbio.1001555> (not
  read; unverified), for the remark.
