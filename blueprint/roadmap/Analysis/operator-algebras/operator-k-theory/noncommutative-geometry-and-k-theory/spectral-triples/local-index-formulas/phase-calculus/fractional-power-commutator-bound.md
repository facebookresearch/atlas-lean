# Uniform fractional-power commutator estimates

Let $a\in\mathcal D_0$ in the selected involutive calculus, and set $\nabla a=[\Delta,a]$. For $0\le\alpha\le1/2$, $[\Delta^{-\alpha},a]$ has full-scale order at most $-2\alpha-1$. For each fixed real $s$ its norm $H^{s-2\alpha-1}\to H^s$ is bounded uniformly in $\alpha$.

## Proof sketch

Use the nonnegative estimates for $\nabla a\in\mathcal D_1$, $\nabla^2a\in\mathcal D_2$ and their formal adjoints to obtain full-scale bounds. Cauchy calculus and $[R_\lambda,a]=R_\lambda\nabla aR_\lambda$ give the exact leading term $-\alpha(\nabla a)\Delta^{-\alpha-1}$ plus the contour remainder $\frac1{2\pi i}\int\lambda^{-\alpha}R_\lambda(\nabla^2a)R_\lambda^2d\lambda$. The leading term has the asserted order. For the remainder distribute total resolvent gain $2\alpha+3$ among its three resolvents; the weighted-resolvent estimate gives a uniform integrable $|\lambda|^{-3/2}$ bound at the asserted input/output levels. Local uniformity of differential scale norms comes from interpolation. The formula extends to $\alpha=0$ by norm continuity on fixed slightly weaker spaces and its value on the dense smooth core, where the commutator is zero.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [Analytic order on all real spectral levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-spectral-analytic-order.md)
- [Complex powers of an invertible spectral Laplacian](../differential-calculus/complex-powers-of-a-spectral-laplacian.md)

## Proof depends on

- [Differential operators act on the full nonnegative Hilbert scale](../differential-calculus/differential-sobolev-scale-estimate.md)
- [Expansion of differential commutators with a resolvent](../multiple-zeta-brackets/resolvent-commutator-expansion.md)
- [Adjoint extension from nonnegative to all real levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/adjoint-extension-to-full-scales.md)
- [Composition of full-scale analytic orders](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/full-scale-order-composition.md)
- [Uniform weighted resolvents of the phase Laplacians](uniform-phase-laplacian-resolvents.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Lemma 4.20 and complete Cauchy remainder proof, pp.96–97; Lemma 4.30 and its power-commutator consequence, p.101; this uniform interval bound is the explicit two-term estimate.
