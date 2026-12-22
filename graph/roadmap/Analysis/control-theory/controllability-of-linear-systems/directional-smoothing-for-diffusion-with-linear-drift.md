# Directional smoothing for diffusion with linear drift

Let $B$ be a real $d\times d$ matrix and $Q=CC^\top$ with $C$ any real $d\times l$ matrix. For $f\in L^2(\mathbb R^d,dx)$ and $t\ge0$, let $S(t)f=u(t)$, where $u\in C([0,\infty);L^2(\mathbb R^d))$ is the unique solution, in the sense of distributions on $(0,\infty)\times\mathbb R^d$, of

$$\partial_t u+(Bx)\cdot\nabla u=\operatorname{tr}(Q\nabla^2u),\qquad u(0)=f\in L^2(\mathbb R^d,dx).$$

The measure is ordinary Lebesgue measure, not an invariant Gaussian measure. For $t>0$, the energy needed by the linear control system $\dot y=By+Cw$ to reach $v$ from zero is

$$\mathcal E_t(v)=\inf_{y(0)=0,\ y(t)=v}\int_0^t |w(s)|^2ds,\qquad G_t=\int_0^t e^{sB}CC^\top e^{sB^\top}\,ds.$$

Take the infimum over square-integrable controls and assign $+\infty$ to an unreachable target. For each integer $k\ge1$ and fixed real spatial direction $v$, the exact operator norm of the repeated output derivative $\partial_v^k=(v\cdot\nabla)^k$ (the supremum of $\|\partial_v^k S(t)f\|_2$ over $\|f\|_2\le1$, with the derivative taken in the sense of distributions and its norm read as $+\infty$ when it is not square-integrable) is

$$\|\partial_v^k S(t)\|_{2\to2}=e^{t\operatorname{tr}B/2}\left(\frac{k}{2e}\,\mathcal E_t(v)\right)^{k/2}.$$

Here $e$ is the base of the natural logarithm. In a reachable direction $\mathcal E_t(v)=v^\top G_t^+v$, where $G_t^+$ inverts $G_t$ on its range and is zero on its kernel. An infinite right-hand side means that no bounded derivative estimate holds, already on data with smooth compactly supported Fourier transform. For $v=0$ the norm is zero. Every finite positive norm above can be approached by frequency-localized data.

The leading small-time constant depends on more than the dimension of the reachable space. Put $E_{-1}=0$, $E_j=\sum_{i=0}^j\operatorname{ran}(B^i C)$ and $E=E_{d-1}$. Decompose $E$ orthogonally into its nonzero layers $H_j=E_j\cap E_{j-1}^\perp$, with projections $P_j$ and largest index $m$. If $E=0$ there are no nonzero reachable directions. Otherwise define on $E$ the positive definite block matrix $M$ by

$$A_j=P_j B^j C/j!,\qquad M_{ij}=\frac{A_iA_j^\top}{i+j+1}:H_j\longrightarrow H_i.$$

For $0\ne v\in E$, write $J=\max\{j:P_jv\ne0\}$ and $c(v)=(P_Jv)^\top M^{-1}P_Jv>0$. With Euclidean norms on vectors and operator norms on matrices, let $n$ be the number of nonzero layers, $U=\sum_j\|A_j\|$, $V=n\,e^{\|B\|}\|C\|$, $K=2UV+V^2$ and $\mu$ the least eigenvalue of $M$ on $E$. Then

$$\big|t^{2J+1}\mathcal E_t(v)-c(v)\big|\le\left(\frac{2K}{\mu^2}+\frac2\mu\right)|v|^2\,t\qquad\text{for }0<t\le\min\{1,\mu/(2K)\}.$$

In particular

$$t^{k(J+1/2)}\|\partial_v^k S(t)\|_{2\to2}\longrightarrow \left(\frac{k}{2e}c(v)\right)^{k/2}.$$

The inverse is of the **whole** graded matrix $M$ on $E$, not just its diagonal block for $H_J$.

## Depends on

- [Controllability Gramian](gramian.md)
- [Kalman subspace](kalman-subspace.md)
- [Moore Penrose](../../../LinearAlgebra/matrix-decompositions/generalized-inverses-and-least-squares/moore-penrose/moore-penrose.md)

## Proof depends on

- [Quadratic form of the Gramian](inner-gramian-apply.md)
- [The reachable set from zero is the range of the controllability Gramian](reachable-set-equals-range-of-the-gramian.md)
- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Norm of the exponential is bounded by the exponential of the norm](../../operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/norm-exp-le-exp-norm.md)

## Expansion

A good expansion links pages for:

- Minimum steering energy for a possibly singular controllability Gramian.
- The exact Fourier multiplier norm in a reachable direction.
- The small-time limit of the controllability Gramian on its graded layers.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=195), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2, Theorem 5.2.2(iii), printed pp. 184–186, for the unitary Fourier normalization. The main result is derived here.
