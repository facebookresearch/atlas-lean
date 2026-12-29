# Bourgain–Demeter–Guth $\ell^2$ decoupling for the moment curve

The $\ell^2$ decoupling theorem for the $k$-dimensional moment curve $\gamma_k(t) = (t, t^2, \dots, t^k)$ achieves subpolynomial loss $\delta^{-\varepsilon}$ at the critical exponent $p = k(k+1)$.

Let $k \ge 2$ be an integer and let $\gamma_k(t) = (t, t^2, \dots, t^k)$. For an interval $I \subseteq [0, 1]$ and $g \in L^1([0, 1])$, define the extension operator

$$E_I g(x) = \int_I g(t)\, e^{2\pi i\, x \cdot \gamma_k(t)}\,dt, \qquad x \in \mathbb{R}^k.$$

Let $p = k(k+1)$. Then for every $\varepsilon > 0$ there exists a constant $C_{\varepsilon, k} > 0$ such that for every $\delta \in (0, 1]$ with $\delta^{-1} \in \mathbb{N}$, every ball $B \subset \mathbb{R}^k$ of radius $\delta^{-k}$ and every $g \in L^1([0, 1])$,

$$\|E_{[0,1]} g\|_{L^p(w_B)} \le C_{\varepsilon, k}\, \delta^{-\varepsilon} \left( \sum_{\Delta} \|E_\Delta g\|_{L^p(w_B)}^2 \right)^{1/2},$$

where $\Delta$ ranges over the partition of $[0, 1]$ into intervals of length $\delta$ and $w_B$ is the weight adapted to $B$ used in the source.

## Depends on

- [The moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md)
- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Moment-curve extension decoupling constant](moment-curve-extension-decoupling-constant.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [Subinterval rescaling for moment-curve decoupling](moment-curve-subinterval-rescaling.md)
- [Orthogonality decoupling for moment-curve intervals](moment-curve-l2-orthogonality.md)
- [Lower-dimensional decoupling for moment-curve arcs](moment-curve-lower-dimensional-decoupling.md)
- [Weighted multiscale decoupling quantity for moment-curve interval families](moment-curve-weighted-multiscale-quantity.md)
- [Averaged decoupling quantity for the moment curve](moment-curve-averaged-decoupling-quantity.md)
- [Multiscale iteration for moment-curve decoupling](moment-curve-multiscale-iteration.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)
- [Bourgain–Demeter $\ell^2$ decoupling theorem for the paraboloid](bourgain-demeter-paraboloid-decoupling.md)
- [Bennett–Carbery–Tao multilinear Fourier restriction theorem](../oscillatory-integrals-and-restriction/bennett-carbery-tao-multilinear-restriction.md)
- [Transversal hypersurfaces and the multilinear extension operator](../oscillatory-integrals-and-restriction/transversal-multilinear-restriction-setup.md)

## Expansion

Decompose the Bourgain–Demeter–Guth proof into: (1) affine rescaling invariance of $\gamma_k$ on subintervals of $[0, 1]$, (2) multilinear Kakeya and Brascamp–Lieb inequalities for transversal $k$-tuples of arcs of $\gamma_k$, (3) induction on dimension $k$ handling narrow tuples via lower-degree moment curves, and (4) multiscale ball inflation closing at $p = k(k+1)$.

- Define the multilinear decoupling constant $V_{p,n}(\delta,K)$ for non-adjacent intervals $I_1,\ldots,I_{M_n}$ of length $1/K$ (BDG, Section 7, before Theorem 7.4).
- Prove that for each $K$ there are $\epsilon_p(K)$ with $\lim_{K\to\infty}\epsilon_p(K)=0$ and $C_{K,p}$ such that $V_{p,n}(\delta)\le C_{K,p}\delta^{-\epsilon_p(K)}\sup_{\delta\lesssim\delta'<1}V_{p,n}(\delta',K)$ for $0<\delta\le1$ (BDG, Section 7, Theorem 7.4).

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Theorem 1.2, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
