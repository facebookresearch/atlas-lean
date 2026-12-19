# Unique saddle radius for a large power

Let $B(z)=\sum_{j\ge0}b_jz^j$ be analytic at $0$, with nonnegative coefficients, $b_0>0$ and $\gcd\{j:b_j>0\}=1$, let $R\in(0,+\infty]$ be its radius of convergence and write $T$ for its [spread](large-power-spread.md). Then for every $\lambda$ with $0<\lambda<T$ there is exactly one $\zeta\in(0,R)$ with

$$\frac{\zeta B'(\zeta)}{B(\zeta)}=\lambda.$$

## Depends on

- [Spread of a series used in a large power](large-power-spread.md)

## Proof depends on

- [Mean and variance of the Boltzmann size](boltzmann-size-moments.md)

## Proof outline

The function $r\mapsto rB'(r)/B(r)$ is the mean of the Boltzmann size of parameter $r$, which is strictly increasing on $(0,R)$, and the spread $T$ is its limit as $r\uparrow R$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.8.1, Proposition VIII.7 and its proof, pp. 586–587; Note IV.46, p. 280; §VIII.8.1, the spread (83), p. 586](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [errata](https://ac.cs.princeton.edu/errata), entry for p. 587: the proof of Proposition VIII.7 refers to Note IV.46.
