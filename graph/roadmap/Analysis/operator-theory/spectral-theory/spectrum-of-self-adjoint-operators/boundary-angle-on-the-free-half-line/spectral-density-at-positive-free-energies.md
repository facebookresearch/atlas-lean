# Spectral density at positive free energies

For the free half-line and boundary angle $0\le\alpha<\pi$, the restriction of the left-solution-normalized spectral measure to **positive energies** is absolutely continuous. On $(0,\infty)$ a continuous representative of its density with respect to Lebesgue measure is

$$\frac{d\mu_\alpha}{d\lambda}(\lambda)=\frac{\sqrt\lambda}{\pi(\cos^2\alpha+\lambda\sin^2\alpha)}.$$

This formula describes the restricted measure on $(0,\infty)$; it does not specify its mass at nonpositive energies.

## Depends on

- [Boundary normalization of the free Weyl coefficient](boundary-normalization-of-the-free-weyl-coefficient.md)
- [Spectral measure normalized by the left solution](spectral-measure-normalized-by-the-left-solution.md)
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): the reference measure is now in the energy variable.

## Proof depends on

- [The decaying mode and its boundary coefficient](the-decaying-mode-and-its-boundary-coefficient.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): for $z=\lambda+i\eta$, $\lambda>0$ and $\eta\downarrow0$, the argument of $-z$ tends to $-\pi$, giving $\sqrt{-z}\to-i\sqrt\lambda$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the boundary-limit passage on compact positive-energy intervals; the estimates it needs belong to the Stieltjes inversion step in the Expansion.
- [Regularized integral representation of the free Weyl coefficient](regularized-free-weyl-representation.md)
- [Weighted Stieltjes inversion on bounded intervals](weighted-stieltjes-inversion-on-intervals.md)

## Expansion

Relate the half-weighted bounded-interval inversion formula to the right-limit convention in (9.64) by shifting both endpoints to the right before removing the shift. On each compact interval $[a,b]\subset(0,\infty)$ with $a<b$, justify passage to the boundary limit in the energy integral using the explicit coefficient (9.69), and identify the resulting integral with that of the density in (9.70). Account for the endpoint masses in the inversion formula before concluding equality of the restricted measures on $(0,\infty)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=249), AMS Graduate Studies in Mathematics 157, §9.3, Theorem 9.17, (9.62)–(9.65), and the example (9.69)–(9.70), p. 237; see also §3.4, Theorem 3.23, p. 123.

## Related topics

- [Stieltjes inversion formula](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-perron-inversion-and-weak-convergence.md): the linked inversion formula assumes a finite measure; it is not the general inversion theorem for this half-line spectral measure.
