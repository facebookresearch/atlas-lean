# Component counts in labelled logarithmic sets are asymptotically normal

Let $G$ be the exponential generating function of a labelled class of positive-size components, with radius of convergence $\rho\in(0,\infty)$, and let $F=\operatorname{SET}(G)$. Suppose $G$ extends holomorphically to a Delta domain at $\rho$ and, there as $z\to\rho$,

$$G(z)=\kappa\log\frac{1}{1-z/\rho}+\lambda+O\!\left(\left|\log(1-z/\rho)\right|^{-2}\right),\qquad \kappa>0,$$

where the logarithm is real for $0<z<\rho$. For all sufficiently large $n$ the size-$n$ layer of $F$ is nonempty; for those $n$, let $X_n$ be the number of $G$-components in a structure drawn uniformly from that layer. Then

$$\mathbb E X_n\sim\kappa\log n,\qquad \operatorname{Var}(X_n)\sim\kappa\log n.$$

With $\Phi$ the standard normal cumulative distribution function,

$$\mathbb P\!\left(\frac{X_n-\mathbb E X_n}{\sqrt{\operatorname{Var}(X_n)}}\le x\right)=\Phi(x)+O\!\left((\log n)^{-1/2}\right)$$

uniformly for $x\in\mathbb R$.

## Expansion

- Missing: a coefficient estimate with logarithmic multipliers, uniform in a parameter, from a source that settles it. For functions $f_u$ holomorphic on a common Delta domain at $1$, with $\lvert f_u(z)\rvert\le K\lvert(1-z)^{-a(u)}\rvert\lvert\operatorname{Log}(1-z)\rvert^\beta$ near $1$, $\lvert f_u\rvert\le K$ on the rest of the domain, $\lvert a(u)\rvert\le A$ and $\operatorname{Re}a(u)\le b$, it bounds $[z^n]f_u(z)$ by $Cn^{b-1}(\log n)^\beta$ uniformly in $u$. Note IX.36 (p. 669) prints the factor $n^{B-1}(\log n)^\beta$ under $\operatorname{Re}a(u)\le-B$, which fails for $B<0$; the proof of Proposition IX.14 applies it with $\operatorname{Re}a(u)$ near $\kappa>0$.

## Depends on

- [Set construction on a labelled class](../../symbolic-methods-and-marked-parameters/labelled-symbolic-method/labelled-set-construction.md)
- [Exponential generating function of a labelled class](../../symbolic-methods-and-marked-parameters/labelled-symbolic-method/exponential-generating-function.md)
- [Delta domains](../../singularity-analysis/transfer-theorems/transfer-in-delta-domains/delta-domain.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Uniform distribution on a finite type](../../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)

## Proof depends on

- [Counting components in labelled constructions](../../symbolic-methods-and-marked-parameters/labelled-marked-generating-functions/labelled-component-count-egf.md)
- [Probability generating function at a fixed size](../../symbolic-methods-and-marked-parameters/marked-generating-functions/size-conditioned-pgf.md)
- [Normal convergence from a varying singular exponent](variable-exponent-gaussian-limit.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)
- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.7.1, Proposition IX.14 and its proof, p. 670, which uses Note IX.36, p. 669; §IX.5, Theorem IX.8 and its exact-standardisation comparison, pp. 645–647](https://ac.cs.princeton.edu/home/AC.pdf).
