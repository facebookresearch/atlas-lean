# Transcendence of positive even zeta values

For every integer $m\ge1$, the real number $\zeta(2m)$ is transcendental over $\mathbb Q$. In particular, it is irrational. Equivalently, for every nonzero polynomial $P\in\mathbb Q[X]$,

$$
P\bigl(\zeta(2m)\bigr)\ne0.
$$

## Depends on

- [The zeta series at integer arguments](zeta-series-at-integers.md)

## Proof depends on

- [Even zeta values and Bernoulli numbers](../zeta-even-integers-bernoulli.md)
- [Hermite–Lindemann theorem](../../../diophantine-approximation/transcendence-irrationality/hermite-lindemann.md)

## Proof route

Hermite–Lindemann and $e^{i\pi}=-1$ imply that $\pi$ is transcendental: if $\pi$ were algebraic, the nonzero algebraic number $i\pi$ would have algebraic exponential. Euler's formula writes $\zeta(2m)=c_m\pi^{2m}$ with $c_m\in\mathbb Q$. Its positive defining series shows $c_m\ne0$. If $\zeta(2m)$ were algebraic, then $\pi$ would be algebraic over $\mathbb Q(\zeta(2m))$, as a root of $c_mX^{2m}-\zeta(2m)$. Transitivity of algebraicity gives the contradiction.

## Sources

- S. Fischler, J. Sprang and W. Zudilin, [*Many odd zeta values are irrational*](https://www.cambridge.org/core/journals/compositio-mathematica/article/many-odd-zeta-values-are-irrational/3F6B80B30009E47D75716A96E618779D), *Compositio Mathematica* 155 (2019), introduction, first paragraph (Euler's formula and its transcendence consequence).
