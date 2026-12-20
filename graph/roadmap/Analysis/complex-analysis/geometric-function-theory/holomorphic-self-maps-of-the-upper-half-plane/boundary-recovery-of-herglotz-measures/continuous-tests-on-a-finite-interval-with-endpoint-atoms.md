# Continuous tests on a finite interval with endpoint atoms

For finite real $s<t$ and a continuous test function $f:[s,t]\to\mathbb C$, one has

$$\lim_{y\downarrow0}\int_{(s,t)}f\,d\nu_y=\int_{(s,t)}f\,d\mu+\tfrac12 f(s)\mu(\{s\})+\tfrac12 f(t)\mu(\{t\}).$$

The endpoint values of the test function therefore enter with half their atomic weights. No vanishing condition on $f$ at either endpoint is required.

## Depends on

- [Measures from the imaginary part at positive height](measures-from-the-imaginary-part-at-positive-height.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Interval mass of the Poisson kernel at small height](interval-mass-of-the-poisson-kernel-at-small-height.md): continuity of the test at the center gives its value times the limiting interval mass; away from the center the kernel tends uniformly to zero on compact sets.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for bounded $f$ on the interval the inner integral is bounded by $\|f\|_\infty K_y(w)$, integrable also in the tails by the weighted mass condition.

## Related topics

- [Weighted Stieltjes inversion on half-lines and the whole line](../../../../potential-theory/harmonic-extension-to-a-half-space/weighted-stieltjes-inversion-on-unbounded-intervals.md): gives the corresponding weighted test on the line and half-lines.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=136), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.4, Corollary 3.24, (3.107), p. 124, and the three cases of the pointwise test-function limit on p. 125.
