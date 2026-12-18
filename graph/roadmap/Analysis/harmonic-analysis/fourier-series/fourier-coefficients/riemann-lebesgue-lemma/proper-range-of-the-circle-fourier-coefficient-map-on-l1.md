# The Fourier coefficients of integrable circle functions form a proper subspace of $c_0$

Equip the unit circle $\mathbb T$ with normalized arc length $m$. For a complex $L^1(\mathbb T,m)$ class $f$, define

$$
(\mathcal F f)(k)=\int_{\mathbb T}f(z)\overline z^{\,k}\,dm(z),\qquad k\in\mathbb Z.
$$

The map $\mathcal F:L^1(\mathbb T,m)\to c_0(\mathbb Z,\mathbb C)$ is bounded, complex linear and injective, but not surjective. Here $c_0(\mathbb Z,\mathbb C)$ has the supremum norm and consists of the sequences that tend to zero as $|k|\to\infty$.

## Depends on

- [Unit circle in the plane](../../../../../Topology/knot-theory/knots-links-and-ambient-isotopy/circle1.md)
- [Haar measure](../../../../../MeasureTheory/haar-measure/is-haar-measure.md): use the invariant measure of total mass one on the circle.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Partial Fourier sums](../../summability-kernels/fej-r-kernel-and-fej-r-s-theorem/partial-fourier-sum.md): the character and coefficient definitions, with period $2\pi$.
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [The sequence space $c_0$](../../../../banach-spaces/sequence-spaces/duals-of-p-and-c/c0.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Fourier coefficients along an orthonormal family tend to $0$](../../../../hilbert-spaces/weak-convergence-of-orthonormal-sequences/tendsto-inner-cofinite-zero.md): Bessel's inequality for square-integrable functions.
- [A Fourier coefficient is bounded by the L¹ norm](norm-fourier-coeff-le-integral-norm.md)
- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Bounded inverse theorem](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-inverse-theorem.md)
- [The Dirichlet kernels have divergent $L^1$ norms and bounded Fourier coefficients](dirichlet-kernels-test-the-circle-coefficient-norm.md)

## Expansion

- Prove that $L^2(\mathbb T, m)$ is dense in $L^1(\mathbb T, m)$ (stated without proof in Driver, 2003, proof of Lemma 28.12, p. 604).
- Prove that a complex $L^1(\mathbb T, m)$ class $f$ with $\int_{\mathbb T} f g\, dm = 0$ for every continuous $g$ on $\mathbb T$ vanishes $m$-[almost everywhere](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) (Driver, 2003, Lemma 11.7, p. 263, for the circle with its normalized measure).

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part I](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf#page=616), UC San Diego lecture notes, June 9, 2003, §28.1.1, Lemma 28.12, printed p. 603 and proof with (28.4), p. 604; normalized circle measure at the start of §28.1.1, p. 602.
- Bruce K. Driver, *Analysis Tools with Applications*, Part I, UC San Diego lecture notes, June 9, 2003, §11, Lemma 11.7, p. 263.

## Related topics

- [Riemann–Lebesgue lemma on the circle](tendsto-fourier-coeff-cofinite.md): the $c_0$ part, for the period-$T$ convention.
- [Injectivity of the Fourier-coefficient map](../uniqueness-of-fourier-coefficients/fourier-coeff-injective.md): the result for continuous data, without the range assertion.
