# The time-changed coalescent as the limit of a Wright–Fisher model of varying size

Let $\eta$ be measurable and piecewise continuous with $a \le \eta \le b$ for constants $0 < a \le b$, and consider the neutral Wright–Fisher model whose population size in generation $g$ is $M_g = \lfloor M \eta(g/M) \rfloor$. Then for every $t \ge 0$, the number of ancestral lineages of a sample at generation $\lfloor t M \rfloor$ back converges in law, as $M \to \infty$, to the time-inhomogeneous pure death process that jumps from $k$ to $k - 1$ at rate $\binom{k}{2}/\eta(t)$, that is, Kingman's coalescent run on the clock $R(t) = \int_0^t \eta(s)^{-1}\, ds$.

Count generations backwards from a fixed sample of $n \ge 1$ distinct gene copies at generation $0$, with $M$ large enough that $\lfloor Ma\rfloor \ge n$. At step $g \ge 1$, conditional on the ancestry so far, the lineages choose parents independently and uniformly among the $M_g$ copies in generation $g$. Rates are intensities defined up to equality almost everywhere.

## Depends on

- [Wright–Fisher transition matrix of the lineage count](../../ancestral-lineage-counting-and-tavar-s-formula/wf-lineage-matrix.md): the one-step matrix $P_{n,m}$ on $\{0,\ldots,n\}$ for $m$ possible parents.
- [Generator of Kingman's block-counting process](../../ancestral-lineage-counting-and-tavar-s-formula/block-counting-generator.md): $G_n$ on the same state space.
- [Cumulative coalescence intensity](cum-rate.md): the clock $R$.

## Proof depends on

- [Scaled Wright–Fisher lineage matrix converges to Kingman's generator](../../ancestral-lineage-counting-and-tavar-s-formula/tendsto-smul-wf-lineage-matrix-sub-one.md): $m(P_{n,m}-I)\to G_n$ entrywise as $m\to\infty$, with $I$ the identity matrix.
- [Kingman's theorem for the lineage count](../../ancestral-lineage-counting-and-tavar-s-formula/tendsto-wf-lineage-matrix-pow-floor.md)
  gives the constant-size limit after $\lfloor um\rfloor$ generations for fixed $u \ge 0$ and population size $m$.
- [Time-ordered product limit for near-identity matrices](time-ordered-product-limit-for-near-identity-mat.md): convergence for the grid $0 \le g < tM$, with later factors on the right.
- [Clock and epoch lengths of the variable-size coalescent](deterministic-coalescent-time-change.md): the pure death process with clock $R$ and its jump intensities.
- [Cumulative rate is affine on each piece](cum-rate-piece.md): the clock increment over a constant-size epoch.

## Expansion

1. Uniform convergence of $M(P_{n,\lfloor M\eta(s)\rfloor}-I)$ to $G_n/\eta(s)$ in operator norm on $0 \le s \le t$.
2. The $O(M^{-1})$ difference in operator norm between the products of $P_{n,M_g}$ over $1 \le g \le \lfloor tM\rfloor$ and over $0 \le g < tM$, both in increasing order.
3. Checks: constant $\eta$ recovers [Kingman's theorem for the lineage count](../../ancestral-lineage-counting-and-tavar-s-formula/tendsto-wf-lineage-matrix-pow-floor.md), and piecewise-constant $\eta$ gives a product of matrix exponentials.
   For constant size $\eta\equiv c$ the comparison time is $t/c$.
4. The identity between the time-ordered exponential of $s\mapsto G_n/\eta(s)$ on $[0,t]$ and $\exp(R(t)G_n)$.

## Sources

- R. C. Griffiths and S. Tavaré, Sampling theory for neutral alleles in a varying environment, *Philos. Trans. R. Soc. Lond. B* 344 (1994), 403–410, <https://pubmed.ncbi.nlm.nih.gov/7800710/> (variable size).
