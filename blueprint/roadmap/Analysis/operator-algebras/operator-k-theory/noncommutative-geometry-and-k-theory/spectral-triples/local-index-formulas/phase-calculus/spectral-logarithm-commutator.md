# The logarithm commutator loses one order

For $a\in\mathcal D_0$, the commutator $[\log\Lambda,a]$ has full-scale order at most $-1$. In particular it has a bounded extension $H^{s-1}\to H^s$ for every real $s$.

## Proof sketch

Differentiate the fractional-power Cauchy formula at $\alpha=0$ on the common core. It yields $[\log\Delta,a]=(\nabla a)\Delta^{-1}+\frac1{2\pi i}\int(\log\lambda)R_\lambda(\nabla^2a)R_\lambda^2d\lambda$. The first term has order minus one. At that order the remainder is bounded by $|\lambda|^{-3/2}(1+|\log\lambda|)$ on the fixed contour, which is integrable. This justifies differentiation and the extension. Divide by two since $\log\Lambda=\frac12\log\Delta$.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [Analytic order on all real spectral levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-spectral-analytic-order.md)

## Proof depends on

- [Uniform fractional-power commutator estimates](fractional-power-commutator-bound.md)
- [Uniform weighted resolvents of the phase Laplacians](uniform-phase-laplacian-resolvents.md)
- [Composition of full-scale analytic orders](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-scale-order-composition.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), The Cauchy power-commutator proof of Lemmas 4.20 and 4.30, pp.96–97,101; differentiation at zero is specified by the displayed integrable remainder.
