# Shuai–van den Driessche matrix-theoretic construction of Lyapunov functions

For compartmental disease models whose infected subsystem satisfies $\dot x\le(F-V)x$, the function $Q=w^TV^{-1}x$, with $w$ the left Perron vector of $V^{-1}F$, satisfies $\dot Q\le(R_0-1)w^Tx$ and therefore proves global stability of the disease-free equilibrium when $R_0<1$.

Let $x\in\mathbb{R}^n_{\ge 0}$ be the infected compartments and $y\in\mathbb{R}^m$ the uninfected ones of a model $\dot x=(F-V)x-f(x,y)$, $\dot y=g(x,y)$ whose right-hand side is continuously differentiable on an open set of $\mathbb{R}^n\times\mathbb{R}^m$ containing a compact positively invariant set $\Gamma\subset\mathbb{R}^n_{\ge 0}\times\mathbb{R}^m$, where $F\ge 0$ entrywise, $V$ is a nonsingular M-matrix with $V^{-1}\ge 0$, $V^{-1}F$ is irreducible, $f(x,y)\ge 0$ on $\Gamma$, $f(0,y)=0$ and $D_xf(0,y_0)=0$, so that the linearization of the infected equation at $(0,y_0)$ is $\dot x=(F-V)x$. Let $R_0=\rho(V^{-1}F)$, $w^T>0$ the left Perron eigenvector, $w^TV^{-1}F=R_0w^T$, and let $(0,y_0)\in\Gamma$ be a disease-free equilibrium that attracts every solution of $\dot y=g(0,y)$ in $\Gamma\cap\{x=0\}$ and is stable for it.

**Theorem (Shuai and van den Driessche, 2013).** Under the hypotheses above, $Q=w^TV^{-1}x$ satisfies

$$
\dot Q=(R_0-1)\,w^Tx-w^TV^{-1}f(x,y)\le(R_0-1)\,w^Tx ,
$$

Since $w^TV^{-1}f\ge 0$ and $w>0$, if $R_0<1$ then $\dot Q\le 0$ on $\Gamma$ with equality only where $x=0$; by LaSalle's invariance principle every solution in $\Gamma$ approaches the largest invariant subset of $\{x=0\}$, on which the dynamics reduce to $\dot y=g(0,y)$, so the disease-free equilibrium is globally asymptotically stable relative to $\Gamma$. If $R_0>1$ then $F-V$ has an eigenvalue with positive real part, and since the Jacobian at $(0,y_0)$ is block triangular with diagonal block $F-V$, the disease-free equilibrium is unstable as an equilibrium of the vector field on its open domain (Lyapunov's indirect method); instability relative to $\Gamma$ is not asserted.

## Depends on

None.

## Proof depends on

- [$R_0$ as a threshold for the linearized infected subsystem](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/is-hurwitz-sub-iff-r0-lt-one.md)
- [Perron eigenvector of a nonnegative matrix](../../../../Analysis/numerical-analysis/stationary-iterative-methods/regular-splittings-and-m-matrices/perron-eigenvector-of-a-nonnegative-matrix.md)
- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Next-generation decomposition of the infected subsystem and the left Perron vector of $V^{-1}F$.
2. Computation of $\dot Q$ and global stability relative to $\Gamma$ for $R_0<1$ by LaSalle's principle.
3. Block-triangular Jacobian at the disease-free equilibrium and ambient instability for $R_0>1$.

## Sources

- [Z. Shuai and P. van den Driessche, *Global Stability of Infectious Disease Models Using Lyapunov Functions*, SIAM Journal on Applied Mathematics 73 (2013), 1513-1532](https://doi.org/10.1137/120876642)
