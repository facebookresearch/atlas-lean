# The minimal discriminant at a place of semistable reduction

Let $E$ be an elliptic curve over a number field $k$, with $j$-invariant $j$ and minimal
discriminant ideal $\Delta_{E/k}$. Let $v$ be a finite place of $k$, and write $v$ also for the
additive valuation normalized to take value $1$ on a uniformizer, with $v(0)=+\infty$.
Write $\delta_v$ for the exponent of the prime ideal of $v$ in $\Delta_{E/k}$.

Suppose $E$ has semistable reduction at $v$: the reduction of a minimal integral Weierstrass
equation at $v$ is smooth (good reduction) or nodal (multiplicative reduction). Then

$$\delta_v = \max\{0,-v(j)\} =
  \begin{cases}
    0 & \text{for good reduction}, \\
    -v(j) & \text{for split or nonsplit multiplicative reduction}.
  \end{cases}$$

For $j=0$ the maximum is $0$.

## Depends on

- [Minimal discriminant of an elliptic curve over a number field](../reduction-and-integral-models/reduction-of-elliptic-curves/minimal-discriminant.md), for $\Delta_{E/k}$
- [The order of the minimal discriminant at a finite place](../reduction-and-integral-models/reduction-of-elliptic-curves/minimal-discriminant-ord.md), for $\delta_v$
- [Semistable reduction of abelian varieties](../../abelian-varieties/semistable-reduction-theorem.md), for semistability at $v$
- [Minimal Weierstrass models and the identity component of the Néron model](minimal-weierstrass-model-and-neron-model.md), for the minimal model at $v$

## Proof depends on

- [Attainment of the minimal discriminant order](../reduction-and-integral-models/reduction-of-elliptic-curves/exists-minimal-discriminant-ord.md)
- [Minimal Weierstrass models and the identity component of the Néron model](minimal-weierstrass-model-and-neron-model.md), for the smooth locus and the good reduction criterion

## Sources

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics 106,
  Springer, 2009, Proposition VII.5.1(a)–(b), p. 196, for the reduction criteria; §VIII.8, p. 243,
  for the minimal discriminant ideal; Theorem C.15.2 and Table 15.1, pp. 447–448, columns $I_0$
  and $I_n$ ($n \ge 1$), for the orders of the discriminant and of $j$.
- J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021, Chapter II, §3, pp. 60–61,
  for the convention that semistable reduction includes good reduction.
