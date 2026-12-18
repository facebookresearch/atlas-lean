# Weighted Stieltjes inversion on bounded intervals

Let $\mu$ be a nonnegative measure on the Borel subsets of $\mathbb R$ with $\int_{\mathbb R}(1+x^2)^{-1}\,d\mu(x)<\infty$, with no assumption that $\mu(\mathbb R)$ is finite. Given $A\in\mathbb R$ and $B\ge0$, define $F$ for $\operatorname{Im}z>0$ by

$$F(z)=A+Bz+\int_{\mathbb R}\left(\frac{1}{x-z}-\frac{x}{1+x^2}\right)d\mu(x).$$

For all finite real endpoints $a<b$, one has

$$\lim_{\eta\downarrow0}\frac1\pi\int_a^b\operatorname{Im}F(t+i\eta)\,dt=\mu((a,b))+\frac{\mu(\{a\})+\mu(\{b\})}{2},$$

where $dt$ denotes Lebesgue measure.

## Depends on

- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Weighted bound for a Poisson integral over a bounded interval](compact-poisson-weighted-bound.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, second edition, AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.23, (3.104), pp. 123–124, and the weighted bound in the proof of Corollary 3.24, p. 124. https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf
