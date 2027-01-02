# Bourgain–Demeter–Guth $\ell^2$ decoupling for the moment curve

The $\ell^2$ decoupling theorem for the $k$-dimensional moment curve $\gamma_k(t) = (t, t^2, \dots, t^k)$ achieves subpolynomial loss $\delta^{-\varepsilon}$ at the critical exponent $p = k(k+1)$.

Let $k \ge 2$ be an integer and let $\gamma_k(t) = (t, t^2, \dots, t^k)$. For an interval $I \subseteq [0, 1]$ and $g \in L^1([0, 1])$, define the extension operator

$$E_I g(x) = \int_I g(t)\, e^{2\pi i\, x \cdot \gamma_k(t)}\,dt, \qquad x \in \mathbb{R}^k.$$

Let $p = k(k+1)$. Then for every $\varepsilon > 0$ there exists a constant $C_{\varepsilon, k} > 0$ such that for every $\delta \in (0, 1]$ with $\delta^{-1} \in \mathbb{N}$, every ball $B \subset \mathbb{R}^k$ of radius $\delta^{-k}$ and every $g \in L^1([0, 1])$,

$$\|E_{[0,1]} g\|_{L^p(w_B)} \le C_{\varepsilon, k}\, \delta^{-\varepsilon} \left( \sum_{\Delta} \|E_\Delta g\|_{L^p(w_B)}^2 \right)^{1/2},$$

where $\Delta$ ranges over the partition of $[0, 1]$ into intervals of length $\delta$. The outer $\ell^2$ norm uses counting measure on this partition. The inner $L^p(w_B)$ norms use $w_B(x)\,dx$ without normalization by the volume of $B$, with $w_B$ as in [Extension operator for the moment curve](moment-curve-extension-operator.md).

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [The extended $L^p$ seminorm of a function](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-seminorms-and-their-comparison/the-extended-lp-seminorm-of-a-function.md)
- [The moment curve](../../../Combinatorics/polytopes-simplicial-complexes/cyclic-polytopes/moment-curve.md)
- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Moment-curve extension decoupling constant](moment-curve-extension-decoupling-constant.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [Counting-measure integrals are unordered sums](../../../MeasureTheory/integration/bochner-integration-and-integrability/nonnegative-integration-against-counting-measure/counting-measure-integrals-are-unordered-sums.md)
- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md)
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

- The Brascamp–Lieb dimension criterion, the multilinear Kakeya inequalities for plates and the ball-inflation estimate for separated moment-curve arcs.
- Define the multilinear decoupling constant $V_{p,n}(\delta,K)$ for non-adjacent intervals $I_1,\ldots,I_{M_n}$ of length $1/K$ (BDG, Section 7, before Theorem 7.4).
- Prove that for each $K$ there are $\epsilon_p(K)$ with $\lim_{K\to\infty}\epsilon_p(K)=0$ and $C_{K,p}$ such that $V_{p,n}(\delta)\le C_{K,p}\delta^{-\epsilon_p(K)}\sup_{\delta\lesssim\delta'<1}V_{p,n}(\delta',K)$ for $0<\delta\le1$ (BDG, Section 7, Theorem 7.4).

## Related topics

- [Fourier extension operator for a smooth hypersurface](../oscillatory-integrals-and-restriction/fourier-extension-operator-hypersurface.md)
- [Vinogradov's mean value theorem](../../../NumberTheory/exponential-sums/vinogradov-s-mean-value-theorem/vinogradov-mean-value.md)

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Theorem 1.2, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).
