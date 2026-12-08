# Functional law of large numbers for the unit Poisson process

Let $Y$ be a [unit-rate Poisson process](is-poisson-process.md) with nondecreasing paths. On one event of probability one, for every finite $T>0$,

$$
\lim_{n\to\infty}\sup_{0\le t\le T}\left|\frac{Y(nt)}{n}-t\right|=0,
$$

where $n$ runs through the positive integers and $t$ is real.

## Depends on

- [Poisson process](is-poisson-process.md)

## Proof depends on

- [Strong law for unit-rate Poisson counts at integer times](poisson-counts-at-integer-times.md)

## Remarks

The functional central limit theorem concerns the centered fluctuations $(Y(nt)-nt)/\sqrt n$ in the Skorokhod space. It is a separate result, not a consequence of this law of large numbers.

## Expansion

Work on a nondecreasing path on which the integer-time strong law holds. For $0<\varepsilon<1$ choose an integer $K\ge1$ so that $|Y(j)-j|\le\varepsilon j$ for all integers $j\ge K$. If $nt\ge K$, let $j=\lfloor nt\rfloor$. The bounds $Y(j)\le Y(nt)\le Y(j+1)$ give an absolute error of at most $\varepsilon T+(1+\varepsilon)/n$. If $nt<K$, the absolute error is at most $(Y(K)+K)/n$. Let $n$ tend to infinity and then let $\varepsilon$ tend to zero. The event for the integer-time law works for every finite $T$.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://doi.org/10.1002/9780470316658), Wiley (1986), Chapter 11, §2, p. 456, display (2.5). This is the stated integer-scale uniform law for the centered unit-rate Poisson counts.
