# Bourgain–Demeter–Guth $\ell^2$ decoupling for the moment curve

The $\ell^2$ decoupling theorem for the $k$-dimensional moment curve $\gamma_k(t) = (t, t^2, \dots, t^k)$ achieves subpolynomial loss $\delta^{-\varepsilon}$ at the critical exponent $p = k(k+1)$.

Let $k \ge 2$ be an integer and let $\gamma_k(t) = (t, t^2, \dots, t^k)$. For an interval $I \subseteq [0, 1]$ and $g \in L^1([0, 1])$, define the extension operator

$$E_I g(x) = \int_I g(t)\, e^{2\pi i\, x \cdot \gamma_k(t)}\,dt, \qquad x \in \mathbb{R}^k.$$

Let $p = k(k+1)$. Then for every $\varepsilon > 0$ there exists a constant $C_{\varepsilon, k} > 0$ such that for every $\delta \in (0, 1]$ with $\delta^{-1} \in \mathbb{N}$, every ball $B \subset \mathbb{R}^k$ of radius $\delta^{-k}$ and every $g \in L^1([0, 1])$,

$$\|E_{[0,1]} g\|_{L^p(w_B)} \le C_{\varepsilon, k}\, \delta^{-\varepsilon} \left( \sum_{\Delta} \|E_\Delta g\|_{L^p(w_B)}^2 \right)^{1/2},$$

where $\Delta$ ranges over the partition of $[0, 1]$ into intervals of length $\delta$ and $w_B$ is the weight adapted to $B$ used in the source.

For $k = 2$, $\gamma_2(t) = (t, t^2)$ is the parabola in $\mathbb{R}^2$ and the critical exponent is $k(k+1) = 6$, recovering 2D paraboloid decoupling.

## Depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bennett–Carbery–Tao multilinear Fourier restriction theorem](../oscillatory-integrals-and-restriction/bennett-carbery-tao-multilinear-restriction.md)

## Expansion

Derived here, not stated in the source (Bourgain, Demeter and Guth prove only $p = k(k+1)$, in the extension-operator form above, and do not pursue other $p$): in Fourier-support form, with $\Theta_\delta$ the anisotropic cap decomposition of the $\delta$-neighborhood $\mathcal{N}_\delta(\gamma_k)$ over intervals of length $\delta^{1/k}$ (each cap $\theta$ having thickness $\delta^{j/k}$ along $\gamma_k^{(j)}$), the [decoupling constant](l2-decoupling-constant.md) satisfies $D_p(\mathcal{N}_\delta(\gamma_k), \Theta_\delta) \le C_{\varepsilon, k, p}\, \delta^{-\varepsilon}$ for every $2 \le p \le k(k+1)$.

Decompose the Bourgain–Demeter–Guth proof into: (1) affine rescaling invariance of $\gamma_k$ on subintervals of $[0, 1]$, (2) multilinear Kakeya and Brascamp–Lieb inequalities for transversal $k$-tuples of arcs of $\gamma_k$, (3) induction on dimension $k$ handling narrow tuples via lower-degree moment curves, and (4) multiscale ball inflation closing at $p = k(k+1)$.

## Remarks

Applying moment-curve decoupling at scale $\delta = X^{-k}$ with $p = 2s$ to the Weyl sum $\sum_{n=1}^X e^{2\pi i (n \alpha_1 + \dots + n^k \alpha_k)}$ directly proves [Vinogradov's mean value theorem](../../../NumberTheory/exponential-sums/vinogradov-s-mean-value-theorem/vinogradov-mean-value.md) for [The Vinogradov mean value count](../../../NumberTheory/exponential-sums/vinogradov-s-mean-value-theorem/j.md).

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Theorem 1.2, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
