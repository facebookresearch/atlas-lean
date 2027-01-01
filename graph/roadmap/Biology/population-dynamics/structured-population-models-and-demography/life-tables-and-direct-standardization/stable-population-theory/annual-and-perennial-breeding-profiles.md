# Breeding-age profiles of annuals and immortal perennials

Count breeders just before reproduction each year. All offspring survive to breed at age one.
An annual produces $B \ge 0$ offspring and dies. An immortal perennial produces $b > 0$ offspring
every year from age one onwards. Both fertilities are real means.

The annual has the one-class [Leslie matrix](../../leslie-matrix-model/leslie-matrix.md) $[B]$.
The perennial has a class for each integer age $x \ge 1$, with no last class. Its update $T$ on
nonnegative, summable real age profiles $v$ is

$$
(Tv)_1 = b\sum_{x=1}^{\infty} v_x, \qquad (Tv)_{x+1} = v_x \quad (x \ge 1).
$$

A growth factor is a nonnegative real number $\lambda$ for which the update multiplies some
nonnegative profile of total mass one by $\lambda$. The annual's only growth factor is $B$.
The perennial has only positive growth factors. For $\lambda > 0$, the perennial has growth
factor $\lambda$ exactly when the series $\sum_{x=1}^{\infty} b\lambda^{-x}$ converges to one.
For every trial value $\lambda > 1$,

$$
\sum_{x=1}^{\infty} b\lambda^{-x} = \frac{b}{\lambda-1}.
$$

At the [unique positive root](../../life-tables/perennial-has-sum-iff.md) $\lambda=b+1$,
there is a unique nonnegative profile of mass one satisfying $Tv=\lambda v$, namely
$v_x=b/(b+1)^x$ for every $x \ge 1$.

## Depends on

- [Leslie matrix](../../leslie-matrix-model/leslie-matrix.md)

## Proof depends on

- [Discrete Euler–Lotka equation for the finite annual model](../../leslie-matrix-model/sum-fertility-mul-survivorship-div-pow-e.md)
- [Tail of a geometric series](../../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)
- [Growth factor of the immortal perennial](../../life-tables/perennial-has-sum-iff.md)

## Sources

- The profile characterization and series evaluation are derived here. The [life-history credits](README.md#life-history-credits) concern only the breeding conventions.
