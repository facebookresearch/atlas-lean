# Approximating data by cutoffs near the missing point

Fix $\lambda\in[0,1]$ and let $M$ be multiplication by $x$ on complex $L^2([0,1],dx)$. For $f$ in this space and a positive integer $n$, take $f_n(x)=f(x)$ where $|x-\lambda|\ge1/n$, and $f_n(x)=0$ elsewhere. Each $f_n$ is in the range of $M-\lambda I$: a preimage equals $f(x)/(x-\lambda)$ on the retained set and is zero elsewhere. Moreover $\|f_n-f\|_2\to0$. Thus the shifted range is dense, even though it is not the entire space.

## Depends on

- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Shifting a multiplication operator by a scalar](../../../integral-and-multiplication/multiplication-operators-on-l/algebra-map-sub-lp-mul-clm.md)
- [An essentially bounded multiple of an $L^2$ function is in $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/mem-lp-mul-of-mem-lp-top.md)
- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Constants outside the shifted range](constants-outside-the-shifted-range.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=5), World Scientific, §9.2, Example 9.5, p. 219, the piecewise cutoff and its square-integrable preimage.
