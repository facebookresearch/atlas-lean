# L² estimate for a singular metric with a uniform curvature bound

Let $(X,\omega)$ be a weakly pseudoconvex Kähler manifold of complex dimension $n$: $X$ admits
a smooth plurisubharmonic exhaustion. Equip a holomorphic line bundle $F$ on $X$ with a singular
Hermitian metric $h$. In each local holomorphic frame $e$ write $|e|_h^2=e^{-\varphi}$, with
$\varphi\in L^1_{\mathrm{loc}}$. Assume that for a **constant** $\varepsilon>0$ the curvature
satisfies

$$i\Theta_{F,h}=i\partial\bar\partial\varphi\ \ge\ \varepsilon\omega$$

in the sense of currents. For an $F$-valued form $u=u_e\otimes e$, the notation
$|u|^2e^{-\varphi}$ means $|u_e|_\omega^2 e^{-\varphi}$ in this frame, the global squared norm
$|u|_{\omega,h}^2$. Set $dV_\omega=\omega^n/n!$ and take $D''=\bar\partial_F$ in the sense of
distributions.

For $1\le q\le n$, let $g$ be an $F$-valued $(n,q)$-form with $D''g=0$ and
$\int_X |g|^2 e^{-\varphi}\,dV_\omega<\infty$. There exists an $F$-valued $(n,q-1)$-form $f$
with $D''f=g$ and

$$\int_X |f|^2 e^{-\varphi}\,dV_\omega
\le \frac{1}{q\varepsilon}\int_X |g|^2 e^{-\varphi}\,dV_\omega.$$

## Depends on

- [L² estimate for a positive line bundle](positive-line-bundle-l2-estimate.md), for weak
  pseudoconvexity, the bidegrees and the $L^2$ equation
- [Currents of integration and the support theorems](currents-of-integration.md), for derivatives
  of locally integrable weights and positivity of $(1,1)$-currents

## Proof depends on

- [L² estimate for a positive line bundle](positive-line-bundle-l2-estimate.md), including the
  extension to singular metrics by regularization after (5.2)

## Sources

- J.-P. Demailly, *L² Vanishing Theorems for Positive Line Bundles and Adjunction Theory*,
  CIME lectures, Cetraro, 1994, [arXiv:alg-geom/9410022v3](https://arxiv.org/abs/alg-geom/9410022v3)
  (28 February 1995), (3.10) and Definition (3.12), pp. 24–25; §5, Corollary (5.3) with the
  paragraphs immediately before and after it, p. 33. The notes use a weight on the norm, here
  $\varphi/2$, so their squared norm has weight $e^{-\varphi}$. As in (5.2), the printed $p$
  for the first degree of $f$ denotes $n$.
