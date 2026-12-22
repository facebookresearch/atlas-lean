# Multiscale iteration for moment-curve decoupling

Fix an integer $n\ge3$, and let $p<n(n+1)$ be sufficiently close to $n(n+1)$. Assume that for every integer $m$ with $2\le m<n$ and every $\varepsilon>0$, the [decoupling constant](moment-curve-extension-decoupling-constant.md) satisfies $V_{m(m+1),m}(\delta)\lesssim_\varepsilon\delta^{-\varepsilon}$ for $0<\delta\le1$. Fix $K\ge2n!$ and the separated intervals used to define the [multiscale quantity $D_t$](moment-curve-multiscale-decoupling-quantity.md) and the [averaged quantity $A_p$](moment-curve-averaged-decoupling-quantity.md).

For every $W>0$, there exist a finite index set $\mathcal I$ and positive real numbers $b_\alpha,\gamma_\alpha$, $\alpha\in\mathcal I$, such that

$$
\sum_{\alpha\in\mathcal I}\gamma_\alpha<1,
\qquad
\sum_{\alpha\in\mathcal I}b_\alpha\gamma_\alpha>W.
$$

For every sufficiently small $u>0$, with the smallness depending only on $W$, every $0<\delta\le1$, every ball $B^n\subset\mathbb R^n$ of radius $\delta^{-n}$, and every complex-valued $g\in L^1([0,1])$, one has

$$
A_p(u,B^n,u)
\lesssim_{\varepsilon,K,W}
\delta^{-\varepsilon}
V_{p,n}(\delta)^{1-\sum_{\alpha\in\mathcal I}\gamma_\alpha}
D_p(1,B^n)^{1-\sum_{\alpha\in\mathcal I}\gamma_\alpha}
\prod_{\alpha\in\mathcal I}
A_p(ub_\alpha,B^n,ub_\alpha)^{\gamma_\alpha},
\qquad \varepsilon>0.
$$

The implicit constant depends only on $\varepsilon$, $K$, $W$, $n$ and $p$.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Moment-curve extension decoupling constant](moment-curve-extension-decoupling-constant.md)
- [Multiscale decoupling quantity for separated moment-curve intervals](moment-curve-multiscale-decoupling-quantity.md)
- [Averaged decoupling quantity for the moment curve](moment-curve-averaged-decoupling-quantity.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [Orthogonality decoupling for moment-curve intervals](moment-curve-l2-orthogonality.md)
- [Lower-dimensional decoupling for moment-curve arcs](moment-curve-lower-dimensional-decoupling.md)
- [Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid](bourgain-demeter-paraboloid-decoupling.md)

## Expansion

- Prove that for orthogonal projections $\pi_j$ onto $k$-dimensional subspaces $V_j$ of $\mathbb R^n$, $j=1,\ldots,m$, the Brascamp–Lieb quantity $\sup\|(\prod_j|g_j\circ\pi_j|)^{1/m}\|_{L^{2n/k}(\mathbb R^n)}/(\prod_j\|g_j\|_{L^2(V_j)})^{1/m}$ is finite if and only if $\dim V\le\frac{n}{km}\sum_{j=1}^m\dim\pi_j(V)$ for every linear subspace $V\subset\mathbb R^n$ (BDG, Section 6, Theorem 6.1).
- Prove that under that condition, $m$ families of plates in a ball of radius $4R$, whose $k$ short axes of length $R^{1/2}$ span $V_j$ and whose other axes have length $R$, satisfy the multilinear Kakeya inequality of Proposition 6.2 (BDG, Section 6, Proposition 6.2).
- Prove that $M_n$ families of such plates, oriented along the spaces $V_k(t)$ with $t\in I_j$, satisfy the multilinear Kakeya inequality of Theorem 6.5 with loss $R^\varepsilon$ (BDG, Section 6, Theorem 6.5).
- Prove that for $1\le k\le n-1$ and $p\ge2n$, the average over a finitely overlapping cover of a ball of radius $\rho^{-(k+1)}$ by balls of radius $\rho^{-k}$ satisfies the ball-inflation inequality of Theorem 6.6 with loss $\rho^{-\varepsilon}$ (BDG, Section 6, Theorem 6.6).

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 2 and Section 8, Theorem 8.3 and its preceding definitions, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
