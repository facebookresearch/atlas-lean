# Divergence of Fourier sums on a countable dense set

There exist a continuous function $f:[-\pi,\pi]\to\mathbb C$ and a countable dense subset $D$ of $[-\pi,\pi]$ such that, for each $x\in D$, the sequence of symmetric Fourier sums $S_N f(x)$ has no limit in $\mathbb C$. Here density means that $D$ meets every nonempty relatively open subinterval. The sums and their coefficients are

$$
\widehat f(k)=\frac{1}{2\pi}\int_{-\pi}^{\pi} f(t)e^{-ikt}\,dt,
\qquad S_N f(x)=\sum_{k=-N}^{N}\widehat f(k)e^{ikx}.
$$

## Depends on

- [Symmetric Fourier partial sums](../fourier-partial-sum.md): for this interval convention, periodize the restriction to $[-\pi,\pi)$ to compute the coefficients. Changing a value at an endpoint does not affect the integral, and the trigonometric partial sums themselves have the same value at $-\pi$ and $\pi$.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): for the countable dense subset of the interval.

## Proof depends on

- [Rational density in an Archimedean ordered field](../../../../../SetTheory/number-systems/archimedean-property-of-the-real-line/rational-density.md)
- [Unbounded Fourier sums at a fixed point](unbounded-fourier-sums-at-a-fixed-point.md)
- [Baire category theorem for completely pseudometrizable spaces](../../../../../Topology/general-topology/baire-category-theorem.md): applied to the complete space of continuous periodic functions with the supremum norm.
- [Density of a countable intersection of dense $G_\delta$ sets](dense-intersection-of-dense-g-deltas.md)
- [The integral over one period is independent of the starting point](integral-over-a-period.md): use the periodic witness to pass from $[0,2\pi]$ to $[-\pi,\pi]$.
- [Boundedness of a convergent sequence](../../../../sequences-and-series/limits-of-real-sequences/convergent-bounded.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University lecture notes, 2025, [§2.10, Remark 2.51(2), p. 36](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=39) (divergence on some countable dense set, stated without proof; the rationals are an example of a dense set) and [§2.3, Definition 2.18, p. 15](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=18) (normalization).
- Paul Garrett, [*Fourier series, II*, §1](https://www-users.cse.umn.edu/~garrett/m/fun/notes_2012-13/05b_banach_fourier.pdf), University of Minnesota lecture notes, 25 September 2012, Corollary 1.0.1, pp. 1–2. The prescribed-countable-set conclusion allows the choice $D=\mathbb Q\cap[-\pi,\pi]$. The witness is continuous and periodic before restriction to the interval.
- Mathlib, [`dense_iInter_of_Gδ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Baire/Lemmas.lean#L214-L216).

## Related topics

- [Carleson's theorem](../carleson-ae-tendsto.md)
