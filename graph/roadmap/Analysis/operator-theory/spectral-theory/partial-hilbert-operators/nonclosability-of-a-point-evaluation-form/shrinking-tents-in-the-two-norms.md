# Shrinking tents in the two norms

Fix $c\in[0,1]$. For each positive integer $n$ set

$$f_n(x)=\max\{0,1-n|x-c|\},\qquad 0\le x\le1.$$

These functions lie in the continuous domain of $q_c$. They form a Cauchy sequence in the form norm: $\|f_n-f_m\|_{q_c}\to0$ as $n,m\to\infty$. Nevertheless their norms have different limits:

$$\|f_n\|_2\longrightarrow0,\qquad \|f_n\|_{q_c}\longrightarrow1.$$

In particular the same sequence works with a tent centered at either endpoint.

## Depends on

- [Point-evaluation form on continuous representatives](point-evaluation-form-on-continuous-representatives.md)
- [Complete uniform space](../../../../../Topology/uniform-spaces/complete-space.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): apply to $|f_n|^2$ on the unit interval: the tents are bounded by one and vanish eventually at every $x\ne c$.
- [Lebesgue measure of a half-open interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): the exceptional singleton has Lebesgue measure zero.
- [Normed vector space](../../../../banach-spaces/normed-spaces/normed-space.md): the difference of any two tents vanishes at $c$, so its form norm equals its Hilbert norm, which is at most the sum of the individual Hilbert norms.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=93), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.3, point-evaluation example beginning on p. 80, shrinking-tent sequence and its norm limits on p. 81.
