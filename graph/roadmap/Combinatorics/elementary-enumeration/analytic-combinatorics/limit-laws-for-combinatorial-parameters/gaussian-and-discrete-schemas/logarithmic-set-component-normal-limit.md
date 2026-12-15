# Component-count limits for labelled sets of logarithmic components

Let $G$ be the component EGF of a labelled set construction, with only positive-size components and with radius of convergence $\rho\in(0,\infty)$. Suppose $G$ extends to a $\Delta$-domain in $z/\rho$ and, there as $z\to\rho$,

$$G(z)=\eta\log\frac{1}{1-z/\rho}+\lambda+O\bigl(|\log(1-z/\rho)|^{-2}\bigr),\qquad \eta>0,$$

where $\lambda$ is constant and the logarithm is real on the interval $0<z<\rho$. For all large $n$ the size-$n$ layer is nonempty. Draw from that layer uniformly and count the components. The mean and variance of this count are both asymptotic to $\eta\log n$. With its exact mean and standard deviation used to standardise it, the CDF differs from $\Phi$ by $O((\log n)^{-1/2})$ uniformly on $\mathbb R$.

## Expansion

Missing: the labelled SET and marked SET identities, the compact-uniform power model, and uniform logarithmic-multiplier transfer (p. 104, p. 164, and Note IX.36, p. 669).

## Depends on

- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)

## Proof depends on

- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)
- [The complex gamma function has no zeros away from its poles](../../../../../Analysis/special-functions/gamma-function/gamma-function-no-zeros.md)
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [Probability generating function at a fixed size](../../symbolic-methods-and-marked-parameters/marked-generating-functions/size-conditioned-pgf.md)
- [Exponential generating function of a marked class](../../symbolic-methods-and-marked-parameters/marked-generating-functions/exponential-marked-series.md)
- [Local contour bounds for Delta transfer](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/local-contour-bound-for-delta-transfer.md)
- [Stirling expansion in a complex sector](../../singularity-analysis/transfer-theorems/sectorial-stirling-expansion.md)
- [Recurrence of the gamma function](../../../../../Analysis/special-functions/gamma-function/gamma-function-recurrence.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, Proposition IX.14 and its proof, p. 670, referring to Note IX.36, p. 669; §VII.2, Theorem VII.1(i), p. 446 (unmarked coefficient)](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [§II.2.1, Theorem II.1, labelled SET entry, p. 104](https://ac.cs.princeton.edu/home/AC.pdf); [§III.3, labelled marking convention, Eq. (17), p. 164; §III.4, Theorem III.2, Set row, p. 175](https://ac.cs.princeton.edu/home/AC.pdf); [Theorem VI.1, pp. 381–384](https://ac.cs.princeton.edu/home/AC.pdf).
