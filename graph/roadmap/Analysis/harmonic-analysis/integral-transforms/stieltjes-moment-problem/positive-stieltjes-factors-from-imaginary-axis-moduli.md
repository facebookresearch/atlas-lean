# Positive Stieltjes factors from imaginary-axis moduli

For a Borel probability $\mu$ on $[0,\infty)$ set $F_\mu(z)=\int (z+x)^{-1}\,d\mu(x)$ on the slit plane $\mathbb C\setminus(-\infty,0]$. There is a unique probability $\nu$ on the same half-line such that

$$ |F_\mu(i\sqrt s)|^2=F_\nu(s)\qquad(s>0). $$

Conversely **every** probability $\nu$ has exactly one such probability factor $\mu$. Thus the exact range of the squared modulus as a function of squared frequency is the whole class of normalized positive Stieltjes transforms, not a larger class of positive functions. The correspondence $\Phi:\mu\mapsto\nu$ is a homeomorphism for weak convergence of probabilities. No moments, densities, compact supports or assumptions about an outer factor are required.

An explicit forward rule is to draw independent $X,Y$ with law $\mu$. Given $X=x,Y=y$ with $x+y>0$, output $x^2$ with probability $x/(x+y)$ and $y^2$ with probability $y/(x+y)$; output zero if both draws vanish. The output law is $\nu$. In particular

$$\nu(\{0\})=\mu(\{0\})^2,\qquad \operatorname{supp}\nu=\{x^2:x\in\operatorname{supp}\mu\}.$$

For every $r\ge0$, with $T=\mu((r,\infty))$,

$$ T\ \le\ \nu((r^2,\infty))\ \le\ 2T-T^2.$$

For a finitely supported $\nu$, even if it has an atom at zero, the inverse is a rational function with explicitly determined interlacing poles and zeros. For general $\nu$ the inverse is the weak limit of these finite factorizations.

## Depends on

- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Convergence in distribution through bounded continuous functions](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Stieltjes inversion formula](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md)
- [Rectangle uniqueness for measures on $\mathbb{R}^d$](../../../../MeasureTheory/measures/uniqueness-of-measures-on-euclidean-space/eq-of-forall-ioc-eq.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Bounded holomorphic functions on the punctured plane are constant](../../../complex-analysis/entire-functions/liouville-type-theorems/eq-on-const-of-differentiable-on-compl-z.md)
- [Prokhorov's theorem, sequential form on $\mathbb{R}$](../../../../Probability/convergence-of-measures/prokhorov-theorem/prokhorov-sequential.md)
- [Probability measures on a separable metrizable space form a separable metrizable space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-separable-metrizable-space.md)

## Expansion

A good expansion links these prerequisites:

- For a Borel probability $\mu$ on $[0,\infty)$, $F_\mu$ is holomorphic on the slit plane and satisfies $F_\mu(\bar z)=\overline{F_\mu(z)}$ (Teschl, §3.2, (3.62)–(3.63) and Theorem 3.9, printed p. 112, for the Borel transform).
- A Borel probability $\nu$ on $[0,\infty)$ is determined by the values $F_\nu(s)$, $s>0$.
- The two-draw identity: the output law $\nu$ of the two-draw rule satisfies $F_\nu(s)=|F_\mu(i\sqrt s)|^2$ for $s>0$.
- Two Borel probabilities $\mu_1,\mu_2$ on $[0,\infty)$ with $|F_{\mu_1}(it)|=|F_{\mu_2}(it)|$ for every $t>0$ are equal.
- For a finitely supported $\nu$ on $[0,\infty)$, the zeros of $v\mapsto F_\nu(-v)$ interlace with the support points, giving $F_\nu$ as a ratio of two products of linear factors.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), §3.2, (3.62)–(3.63) and Theorem 3.9, printed p. 112, for the Borel transform $m_\mu(w)=\int(x-w)^{-1}\,d\mu(x)$ of a measure; the transform $F_\mu(z)=m_\mu(-z)$ used here is its reflection. The main result is derived here.
