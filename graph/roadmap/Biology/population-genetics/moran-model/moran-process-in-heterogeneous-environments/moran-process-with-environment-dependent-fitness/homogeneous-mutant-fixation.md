# Fixation of a uniformly placed mutant at homogeneous rates

Let $E$ be a [Moran environment](environment.md) with $N \ge 1$ sites partitioned into $m$ nonempty environments. Suppose that in every environment $i$ the positive real rates $a_i$ and $b_i$ equal their respective means over sites: $a_i = \bar a$ for [mutants](mean-mutant-rate.md) (type $A$) and $b_i = \bar b$ for [residents](mean-resident-rate.md) (type $B$).

The [fixation probability of a uniformly placed mutant](mutant-fixation.md) is

$$\rho_A^N(E)=\begin{cases}
  1/N & \bar a=\bar b, \\
  \dfrac{1-\bar b/\bar a}{1-(\bar b/\bar a)^N} & \bar a\ne\bar b.
\end{cases}$$

For an arbitrary initial set of mutant sites, see the [reduction to classical Moran fixation](../../fixation-prob-from-eq-moran-fixation.md).

## Remarks

**The source's claims beyond the statement above.**

Kaveh, McAvoy and Nowak state that neutrality is equivalent to $\bar a=\bar b$ in the homogeneous case (Section 2, after Eq. (2)). The [neutrality criterion](../../is-neutral-iff-of-homogeneous.md) requires $N\ge 2$. For $N=1$ the single individual is already fixed: both fixation probabilities are $1$, even for unequal rates.

## Sources

- K. Kaveh, A. McAvoy, M. A. Nowak, "Environmental fitness heterogeneity in the Moran process", Royal Society Open Science (2019), <https://doi.org/10.1098/rsos.181661> (PMC6366185).
