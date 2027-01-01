# The spectral abscissa of a matrix whose exponentials preserve a cone is an eigenvalue

Let $n\ge1$, let $K\subset\mathbb R^n$ be a [positivity cone](is-positivity-cone.md) and $A$ a real $n\times n$ matrix with $e^{tA}K\subseteq K$ for all $t\ge0$. Let $s(A)$ be the largest real part of the eigenvalues of $A$. Then $s(A)$ is an eigenvalue of $A$, with an eigenvector in $K$.

So if $A$ has no eigenvalue $0$ and no eigenvalue with positive real part, then all eigenvalues of $A$ have negative real part.

## Depends on

- [Is Positivity Cone](is-positivity-cone.md)

## Proof depends on

- [Laplace transform of the matrix exponential and of the state of a linear system](../../../../../Analysis/control-theory/realization-theory/laplace-transform-of-the-state-of-a-linear-system.md), for $(z-A)^{-1}=\int_0^\infty e^{-zt}e^{tA}\,dt$ when $\operatorname{Re}z>s(A)$
- [Heine–Borel theorem](../../../../../Topology/metric-spaces/heine-borel.md) and [Bolzano–Weierstrass in a proper pseudometric space](../../../../../Analysis/sequences-and-series/limits-of-real-sequences/bolzano-weierstrass.md), for a convergent subsequence of normalized vectors in $K$

## Expansion

- Source check: compare with the theorem on cross-positive matrices in the source below.

## Sources

- H. Schneider and M. Vidyasagar, *Cross-positive matrices*, SIAM Journal on Numerical Analysis 7 (1970), 508–519, <https://doi.org/10.1137/0707041>, for matrices whose exponentials preserve a cone, as background. The statement in this form and its proof are derived here.
