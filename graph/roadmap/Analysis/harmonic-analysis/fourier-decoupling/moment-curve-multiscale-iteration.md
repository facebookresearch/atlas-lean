# Multiscale iteration for moment-curve decoupling

Fix an integer $n\ge3$, and let $p<n(n+1)$ be sufficiently close to $n(n+1)$. Assume the moment-curve decoupling theorem holds in every integer dimension $m$ with $2\le m<n$. Fix $K\ge2n!$ and the separated intervals used to define $D_t$ and $A_p$.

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

The implicit constant depends only on $\varepsilon$, $K$, $W$, $n$ and $p$; in particular it is independent of $g$ and $\delta$.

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
- Theorem 1.2 in dimensions $2\le m<n$.
- The Brascamp–Lieb and plate inputs of Section 6, Theorem 6.1 and Proposition 6.2.
- The multilinear inequalities and ball-inflation input of Section 6, Theorems 6.5 and 6.6.
- The remaining iteration steps in Section 8.

## Expansion

State Theorems 6.5 and 6.6 and the remaining iteration steps on separate pages, including every cited proof input. Specify the range of $p$, the interval conventions for every scale in this inequality, and the ball-cover conventions in $A_p$. This theorem assumes lower-dimensional decoupling and does not contain the critical-exponent closure of Section 9, Theorem 9.1.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 2 and Section 8, Theorem 8.3 and its preceding definitions, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
