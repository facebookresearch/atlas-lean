# L² estimate for a positive line bundle

Let $(X,\omega)$ be a Kähler manifold of complex dimension $n$, with a smooth
plurisubharmonic exhaustion: a smooth plurisubharmonic function $\psi$ on $X$ for which
$\{\psi<c\}$ is relatively compact for each real $c$. This is the weak pseudoconvexity
assumption. The given metric $\omega$ need not be complete.

Let $F$ be a holomorphic line bundle on $X$ with a smooth Hermitian metric $h$. At each point
$x$ let $0<\gamma_1(x)\le\cdots\le\gamma_n(x)$ be the eigenvalues of $i\Theta_{F,h}$ relative
to $\omega$; in particular the curvature is assumed positive everywhere. Fix $1\le q\le n$ and
put $s_q(x)=\sum_{j=1}^q\gamma_j(x)$. Write $D''=\bar\partial_F$ in the distributional sense,
$dV_\omega=\omega^n/n!$ and $|\cdot|_{\omega,h}$ for the induced pointwise norm.

For every square-integrable $F$-valued $(n,q)$-form $g$ with $D''g=0$ and

$$\int_X\frac{|g|_{\omega,h}^2}{s_q}\,dV_\omega<\infty,$$

there is a square-integrable $F$-valued $(n,q-1)$-form $f$ such that

$$D''f=g,\qquad \int_X|f|_{\omega,h}^2\,dV_\omega
\le\int_X\frac{|g|_{\omega,h}^2}{s_q}\,dV_\omega.$$

## Remarks

The source's claims beyond the statement above.

Demailly states after (5.2), p. 33, that the estimate extends by regularization to singular
Hermitian metrics with positive curvature in the sense of currents. The eigenvalues in the
statement are those of a smooth form. The [uniform curvature bound](singular-metric-l2-estimate.md)
in (5.3) is a current inequality and does not require pointwise eigenvalues of a current.

## Depends on

- [Plurisubharmonicity on an open set](../../../Analysis/complex-analysis/several-complex-variables/complex-hessian/line-tests-for-plurisubharmonicity/plurisubharmonic-on-an-open-set.md),
  in local holomorphic coordinates for the exhaustion
- [Curvature commutator on line-bundle-valued forms](line-bundle-curvature-commutator.md),
  for the curvature eigenvalues relative to $\omega$
- [L² estimates for the ∂̄ operator](l2-estimates-for-the-dbar-operator.md), for $L^2$ forms
  with bundle coefficients and the weak equation

## Proof depends on

- [L² estimates for the ∂̄ operator](l2-estimates-for-the-dbar-operator.md), for Theorem (5.1)
  and the complete Kähler metrics from an exhaustion (Demailly, §5, pp. 31–33)
- [Curvature commutator on line-bundle-valued forms](line-bundle-curvature-commutator.md),
  for the lower bound in bidegree $(n,q)$

## Sources

- J.-P. Demailly, *L² Vanishing Theorems for Positive Line Bundles and Adjunction Theory*,
  CIME lectures, Cetraro, 1994, [arXiv:alg-geom/9410022v3](https://arxiv.org/abs/alg-geom/9410022v3)
  (28 February 1995), §5, weak pseudoconvexity and the change of metric on pp. 32–33,
  Theorem (5.2) and the paragraph before (5.3), p. 33. The $p$ in the printed target bidegree
  $(p,q-1)$ is $n$, as in the data and the proof of (5.2).
