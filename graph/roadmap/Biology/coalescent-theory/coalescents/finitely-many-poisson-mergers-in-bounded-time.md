# Finitely many mergers in bounded time in the Poisson construction

Let $\Lambda$ be a finite measure on $[0, 1]$ with $\Lambda(\{0\}) = 0$, and let $N$ be the Poisson random measure of the [Poisson construction on a finite sample](poisson-construction-on-a-finite-sample.md). For every $n \ge 1$ the event $E_n$ of that construction has probability one: almost surely, every bounded time interval contains only finitely many $n$-effective points, and no two of them have the same time. For every $T \ge 0$, the expected number of $n$-effective points with $t_i \le T$ is at most

$$
\binom{n}{2}\, \Lambda((0, 1])\, T.
$$

So, almost surely, $\Pi^n$ is given by its mergers at the $n$-effective points rather than by the convention used off $E_n$.

## Depends on

- [Poisson construction of the Λ-coalescent on a finite sample](poisson-construction-on-a-finite-sample.md)

## Proof depends on

- [Poisson random measure with σ-finite intensity](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/poisson-random-measure-with-sigma-finite-intensity.md)
- [The Bernoulli subset measure](../../../Probability/random-fields/independent-bernoulli-sampling-of-a-subset/the-bernoulli-subset-measure.md)

## Sources

- N. Berestycki, *Recent Progress in Coalescent Theory*, Ensaios Matemáticos 16, Sociedade Brasileira de Matemática, 2009, read in arXiv:0909.3985v1, <https://arxiv.org/abs/0909.3985v1>, Section 3.1.3: the finite total rate of mergers of at least two of $n$ blocks, (58) (p. 69), and the remark after Theorem 3.2 that this makes the restriction to $\{1, \dots, n\}$ well defined (p. 70).
