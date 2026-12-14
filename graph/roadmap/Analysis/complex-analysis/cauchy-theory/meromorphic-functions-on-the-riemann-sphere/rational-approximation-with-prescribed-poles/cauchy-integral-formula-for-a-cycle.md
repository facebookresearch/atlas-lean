# Cauchy integral formula for a cycle

Let $U\subseteq\mathbb C$ be open, $f:U\to\mathbb C$ [holomorphic](../../cauchy-riemann-equations/holomorphic-function.md), and $\Gamma$ a cycle in $U$ homologous to zero in $U$. Here a chain in $U$ is an expression $\Gamma=a_1\gamma_1+\cdots+a_n\gamma_n$ with $a_i\in\mathbb Z$ and $\gamma_i$ piecewise-$C^1$ paths in $U$, a cycle is a chain equivalent to one with each $\gamma_i$ closed, the winding number is $n(\Gamma;p)=\frac1{2\pi i}\int_\Gamma\frac1{z-p}\,dz$ for $p\notin\Gamma$, homologous to zero in $U$ means $n(\Gamma;p)=0$ for all $p\in\mathbb C\setminus U$, and $\int_\Gamma$ is the corresponding integer-linear combination of path integrals. Here $p\notin\Gamma$ means $p$ lies on none of the constituent paths, and $U\setminus\Gamma$ is $U$ with those images removed. Then for $z\in U\setminus\Gamma$,

$$n(\Gamma;z)f(z)=\frac1{2\pi i}\int_\Gamma\frac{f(\zeta)}{\zeta-z}\,d\zeta.$$

## Depends on

- [Holomorphic function](../../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Cauchy-type integral of a continuous density](../../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md): holomorphicity of $h$ on neighborhoods where one defining integral applies.
- [First derivative of a Cauchy-type integral](../../winding-numbers-of-closed-piecewise-c1-paths/first-derivative-of-a-cauchy-type-integral.md): differentiation under the integral for the Cauchy-type integrals defining $h$.
- [Winding numbers vanish near infinity](../../winding-numbers-of-closed-piecewise-c1-paths/eventually-winding-number-eq-zero.md): the unbounded component of $\mathbb C\setminus\Gamma$ lies in the zero-index set.
- [An entire function of sublinear growth is constant](../../../entire-functions/liouville-type-theorems/exists-const-of-differentiable-of-tendst.md): the Liouville step giving $h\equiv0$.
- Continuity and holomorphicity of the divided difference $g$ (proof of Theorem 4.2.2, exercise, p. 97).
- Openness of the zero-index set as a union of components (proof of Theorem 4.2.2, p. 97).
- Agreement of the two defining integrals on the overlap (proof of Theorem 4.2.2, p. 98).
- The $M\ell/d(z,\Gamma)$ estimate (proof of Theorem 4.2.2, p. 98).

## Expansion

Prove the divided-difference $g$ continuity and holomorphicity in $z$ (proof of Theorem 4.2.2, exercise, p. 97) and the openness of $\{z:n(\Gamma;z)=0\}$ (proof of Theorem 4.2.2, pp. 97–98).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=97), version 1.10 (November 5, 2026), §4.2, Theorem 4.2.2, pp. 97–98.
