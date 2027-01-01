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

## Proof outline

The function $q(t)=h(at)/R_g$ is the probability generating function of a random variable supported by $\mathbb Z_{\ge1}$, since $h(0)=0$, and it is nondegenerate, since an aperiodic support has at least two elements. As $q(b(u)/a)=1/u$, the function $B(u)=a/b(u)$ is the one of [the variance lemma](supercritical-composition-variance-positive.md), so $v(B)=v(q)/m(q)^3>0$. By [the moving-pole lemma](supercritical-composition-moving-pole.md), $p_n(u)=A(u)B(u)^n(1+O(K^{-n}))$ uniformly near $u=1$ with $A(u)=c(u)/c(1)$, as at the end of the proof of Proposition IX.6. The quasi-power pages with $\beta_n=n$ and $\kappa_n=K^n$ then give the mean, the variance and the normal limit.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Proposition IX.6 and proof, Eq. (34) and the normalized uniform coefficient estimate, pp. 650–652; the quasi-power form at the end of the proof, p. 652, to which the proof applies Theorem IX.8](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalization, p. 617; §IX.5, Theorem IX.8 and Lemma IX.1, pp. 645–647](https://ac.cs.princeton.edu/home/AC.pdf).
