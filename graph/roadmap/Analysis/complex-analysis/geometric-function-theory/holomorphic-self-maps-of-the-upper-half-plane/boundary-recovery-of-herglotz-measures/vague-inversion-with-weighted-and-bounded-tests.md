# Vague inversion with weighted and bounded tests

As $y\downarrow0$, the height measures $\nu_y$ converge vaguely to $\mu$, meaning that their integrals converge against every continuous compactly supported test function on $\mathbb R$. More generally,

$$\lim_{y\downarrow0}\int_{\mathbb R}f\,d\nu_y=\int_{\mathbb R}f\,d\mu$$

for every continuous $f:\mathbb R\to\mathbb C$ satisfying $|f(x)|\le C/(1+x^2)$ for some $C<\infty$. If $b=0$ and $\mu(\mathbb R)<\infty$, the same conclusion holds for every bounded continuous $f$, without the decay hypothesis.

## Depends on

- [Measures from the imaginary part at positive height](measures-from-the-imaginary-part-at-positive-height.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Interval mass of the Poisson kernel at small height](interval-mass-of-the-poisson-kernel-at-small-height.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the weighted-test estimate gives a majorant proportional to $(1+w^2)^{-1}$ for $0<y\le1$; a constant majorant suffices when the representing measure is finite.

## Expansion

Attach the convolution bound for the weighted tests in the proof of (3.106), p. 124, and the unit-mass bound for the finite-measure case on p. 125.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=136), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Corollary 3.24, (3.106) and proof, pp. 124–125.
