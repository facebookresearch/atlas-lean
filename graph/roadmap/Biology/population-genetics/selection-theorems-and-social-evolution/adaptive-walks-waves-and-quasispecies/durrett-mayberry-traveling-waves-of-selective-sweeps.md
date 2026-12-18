# Durrett–Mayberry traveling waves of selective sweeps

For an asexual population in which successive beneficial mutations each multiply fitness, Durrett and Mayberry proved that as the population size grows, the times at which successive types take over converge to a deterministic sequence that advances at a constant asymptotic speed.

Let a Moran population of size $N$ consist of types $k = 0, 1, 2, \dots$, type $k$ having relative fitness $(1+s)^k$ with fixed $s > 0$, let each birth produce a type-$(k+1)$ mutant with probability $\mu = N^{-\alpha}$ for fixed $0 < \alpha < 1$, and start from type $0$; measure time in units of $\log N/s$ generations.

**Theorem (Durrett and Mayberry, 2011).** Under the hypotheses above, for each $k \ge 1$ the scaled time $T^N_k$ at which type $k$ first becomes the most numerous type converges in probability as $N \to \infty$ to a deterministic number $t_k$, and the limits have a linear asymptotic rate:

$$
\lim_{N \to \infty}T^N_k = t_k \ \ (k \ge 1), \qquad \lim_{k \to \infty}\frac{k}{t_k} = v(\alpha) > 0,
$$

with $t_k$ and $v(\alpha)$ given explicitly by the authors from the piecewise-linear limits of the logarithmic type sizes; the order of limits is first $N \to \infty$ at fixed $k$, then $k \to \infty$.

## Depends on

- [Clonal interference](../../selection-migration-and-transmission/interference-between-linked-selected-loci/clonal-interference.md)

## Proof depends on

- [Clonal interference](../../selection-migration-and-transmission/interference-between-linked-selected-loci/clonal-interference.md)
- [Extinction probability of a Galton–Watson process](../../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Moran model with successive beneficial types and mutation probability $N^{-\alpha}$.
2. Piecewise-linear limits of logarithmic type sizes and takeover times.
3. Asymptotic linear rate of the limiting takeover sequence.

## Sources

- [R. Durrett and J. Mayberry, *Traveling waves of selective sweeps*, Ann. Appl. Probab. 21 (2011), 699–744](https://doi.org/10.1214/10-aap721)
