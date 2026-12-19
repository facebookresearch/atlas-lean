# Uniform approximation by finite-dimensional subalgebras

**Theorem (Haagerup, quantitative formulation in Peterson, Theorem 3.4).** For each positive integer $m$ and each $\varepsilon>0$ there is a $\delta>0$, depending only on $m$ and $\varepsilon$, with the following property. Let $P$ be a II$_1$ factor with normalized trace $\tau$, write $\lVert x\rVert_2=\tau(x^*x)^{1/2}$, and let $u_1,\dots,u_m$ be unitaries in $P$. Suppose there are unital completely positive maps $\phi:P\to A$ and $\psi:A\to P$, where $A$ is a finite-dimensional von Neumann algebra, with

$$
\lVert\psi(\phi(u_j))-u_j\rVert_2<\delta\qquad(1\le j\le m).
$$

Then there is a finite-dimensional von Neumann subalgebra $D\subseteq P$ whose trace-preserving conditional expectation $E_D:P\to D$ satisfies

$$
\lVert u_j-E_D(u_j)\rVert_2<\varepsilon\qquad(1\le j\le m).
$$

## Depends on

No additional roadmap prerequisites.

## Sources

- J. Peterson, [On ultraproduct approximations and property (T) factors, v2](https://arxiv.org/abs/2605.16669v2), Theorem 3.4 (Haagerup), p. 9.
