# Component counts in labelled logarithmic sets are asymptotically normal

Let $G$ be the exponential generating function of a labelled class of positive-size components, with radius of convergence $\rho\in(0,\infty)$, and let $F=\operatorname{SET}(G)$. Suppose $G$ extends holomorphically to a Delta domain at $\rho$ and, there as $z\to\rho$,

$$G(z)=\kappa\log\frac{1}{1-z/\rho}+\lambda+O\!\left(\left|\log(1-z/\rho)\right|^{-2}\right),\qquad \kappa>0,$$

where the logarithm is real for $0<z<\rho$. Let $X_n$ be the number of $G$-components in a uniformly random size-$n$ $F$-structure. Then

$$\mathbb E X_n\sim\kappa\log n,\qquad \operatorname{Var}(X_n)\sim\kappa\log n.$$

With $\Phi$ the standard normal cumulative distribution function,

$$\mathbb P\!\left(\frac{X_n-\mathbb E X_n}{\sqrt{\operatorname{Var}(X_n)}}\le x\right)=\Phi(x)+O\!\left((\log n)^{-1/2}\right)$$

uniformly for $x\in\mathbb R$.

## Depends on

- [Set construction on a labelled class](../../symbolic-methods-and-marked-parameters/labelled-symbolic-method/labelled-set-construction.md)
- [Exponential generating function of a labelled class](../../symbolic-methods-and-marked-parameters/labelled-symbolic-method/exponential-generating-function.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/delta-domain.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Proof depends on

- [Counting components in labelled constructions](../../symbolic-methods-and-marked-parameters/labelled-marked-generating-functions/labelled-component-count-egf.md)
- [Probability generating function at a fixed size](../../symbolic-methods-and-marked-parameters/marked-generating-functions/size-conditioned-pgf.md)
- [Uniform coefficient transfer with logarithmic multipliers](uniform-logarithmic-multiplier-transfer.md)
- [Normal convergence from a varying singular exponent](varying-exponent-normal-limit.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, Proposition IX.14 and its proof, p. 670; §IX.5, Theorem IX.8 and its exact-standardisation comparison, pp. 645–647](https://ac.cs.princeton.edu/home/AC.pdf).
