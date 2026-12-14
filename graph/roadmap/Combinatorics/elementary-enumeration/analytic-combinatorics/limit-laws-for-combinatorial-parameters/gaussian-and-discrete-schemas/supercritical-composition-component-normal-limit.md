# Component counts in supercritical compositions are asymptotically normal

Let $g$ and $h$ be power series with nonnegative real coefficients and radii of convergence $R_g,R_h>0$. Suppose $g$ extends meromorphically to $|w|<R$ for some $R>R_g$, its unique singularity of least modulus is the simple pole at $w=R_g$, $h(0)=0$, the radial limit of $h$ at $R_h$ is greater than $R_g$, and $h$ is aperiodic. Let $a\in(0,R_h)$ satisfy $h(a)=R_g$, and let $b(u)$ be the analytic solution near $u=1$ of $u h(b(u))=R_g$ with $b(1)=a$. Set

$$F(z,u)=g(uh(z)),\qquad B(u)=\frac{a}{b(u)}.$$

For all sufficiently large $n$, $[z^n]F(z,1)>0$, and the number $X_n$ of $h$-components has probability generating function

$$p_n(u)=\frac{[z^n]F(z,u)}{[z^n]F(z,1)}.$$

Its mean and variance satisfy

$$\mathbb E X_n=nm(B)+O(1),\qquad \operatorname{Var}(X_n)=nv(B)+O(1),$$

where $v(B)>0$. With $\Phi$ the standard normal cumulative distribution function,

$$\mathbb P\!\left(\frac{X_n-\mathbb E X_n}{\sqrt{\operatorname{Var}(X_n)}}\le x\right)=\Phi(x)+O(n^{-1/2})$$

uniformly for $x\in\mathbb R$.

## Depends on

- [Span and period of a coefficient support](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/support-span.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [The pole of a supercritical composition moves analytically](supercritical-composition-moving-pole.md)
- [The variance coefficient for supercritical component counts is positive](supercritical-composition-variance-positive.md)
- [Mean and variance under a quasi-power approximation](quasi-power-moments.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Proposition IX.6 and proof, Eq. (34) and the normalized uniform coefficient estimate, pp. 650–652](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalization, p. 617; §IX.5, Theorem IX.8 and Lemma IX.1, pp. 645–647](https://ac.cs.princeton.edu/home/AC.pdf).
