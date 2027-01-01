# Uniform extraction at a moving algebraic singularity

Let $A,B,C$ be holomorphic on $|z|\le r$, $|u-1|<\epsilon$, for some $r,\epsilon>0$, and fix $\alpha\in\mathbb C$ with $\alpha\notin\mathbb Z_{\le0}$. At $u=1$ suppose that $C(\cdot,1)$ has exactly one zero in $|z|\le r$, simple and at a point $0<\rho<r$, that $B(\rho,1)\ne0$ and that $C_z(\rho,1)C_u(\rho,1)\ne0$. Let $\rho(u)$ be the analytic function near $u=1$ with $C(\rho(u),u)=0$ and $\rho(1)=\rho$. For some $0<r_0\le r$, let $F(z,u)=A(z,u)+B(z,u)C(z,u)^{-\alpha}$ for $|z|<r_0$ and $u$ near $1$, using a single analytic branch of the power. Assume moreover that $F$ is bivariate analytic at $(0,0)$ with non-negative coefficients.

Near $z=1$ and $u=1$, the normalised function $\Psi(z,u)=B(z\rho(u),u)\,C(z\rho(u),u)^{-\alpha}$ has a convergent expansion

$$
\Psi(z,u)=(1-z)^{-\alpha}\sum_{j\ge0}\psi_j(u)(1-z)^j,
$$

with each $\psi_j$ analytic near $u=1$. Then, uniformly for $u$ in a small neighbourhood of $1$, the Taylor coefficients of $F(\cdot,u)$ at $z=0$ satisfy

$$
[z^n]F(z,u)=\psi_0(u)\,\rho(u)^{-n}\,\frac{n^{\alpha-1}}{\Gamma(\alpha)}\left(1+O\!\left(\frac1n\right)\right).
$$

## Depends on

- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)

## Proof depends on

- [A holomorphic zero set as a graph in prescribed coordinates](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/a-holomorphic-zero-set-as-a-graph-in-prescribed-coordinates.md): solve $C(z,u)=0$ for $z=\rho(u)$ near $(\rho,1)$, with $u$ as parameter.
- [Rouché's theorem on a disc](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/rouch-s-theorem/rouche-closed-ball.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [Coefficient expansion of an algebraic power](../../singularity-analysis/transfer-theorems/algebraic-power-coefficients.md)
- [Uniform coefficient transfer for power remainders](uniform-power-remainder-transfer.md)

## Proof outline

The coefficients of $A(z,u)$ are exponentially small compared with $\rho^{-n}$ for $u$ near $1$. The normalised function has its singularity fixed at $z=1$, and $[z^n]F(z,u)=\rho(u)^{-n}[z^n]\Psi(z,u)+[z^n]A(z,u)$. In a fixed Delta domain, $\Psi$ is approximated uniformly by $\psi_0(u)(1-z)^{-\alpha}$, and the uniformity property of singularity analysis gives the estimate.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.2, Theorem IX.12(i)–(ii), p. 676, and its proof, Eqs. (63)–(64), pp. 677–678; Appendix B.5, Theorem B.4, p. 753](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [OpenPartialHomeomorph.hasFPowerSeriesAt_symm for the triangular inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Inverse.lean).
