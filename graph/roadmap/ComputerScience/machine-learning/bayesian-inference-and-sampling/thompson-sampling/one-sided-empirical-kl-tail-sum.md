# Tail sum for small one-sided empirical KL divergence

Let $X_1,X_2,\ldots$ be independent random variables on a probability space, with
values in $[0,1]$ and common mean $p$. Fix $q$ with $0 \le p < q < 1$. For each
integer $s \ge 1$ let $\widehat p_s=(X_1+\cdots+X_s)/s$. Write $d$ for binary relative
entropy in nats and put

$$
d^+(x,q)=\begin{cases}d(x,q)&x<q,\\0&x\ge q.\end{cases}
$$

For every $\eta>0$ there are constants $C>0$ and $\beta>0$, depending only on
$p,q,\eta$, such that for every integer $n\ge 3$, with

$$
k_n=\left\lfloor\frac{(1+\eta)(\ln n+3\ln\ln n)}{d(p,q)}\right\rfloor,
$$

one has

$$
\sum_{s=k_n+1}^{\infty}\mathbb P\!\left(d^+(\widehat p_s,q)<\frac{d(p,q)}{1+\eta}\right)
\le \frac{C}{n^\beta}.
$$

The sum starts at $1$ if $k_n=0$. The observations may be deterministic, including
when $p=0$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Binary Relative Entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/binary-relative-entropy-2.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real power of a real number](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)

## Proof depends on

- [Convexity of the binary relative entropy](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/convexity-of-the-binary-relative-entropy.md)
- [Moment generating function of a law on [0, 1] below that of the Bernoulli law](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/moment-generating-function-below-the-bernoulli-one.md)
- [Expectation of a product of independent functions factors](../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md)
- [Markov's inequality](../../../../Probability/stochastic-calculus/realized-quadratic-variation-from-predictable-qu/measure-ge-le-of-real-integral-div.md)
- [Tail of a geometric series](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md)

## Sources

- A. Garivier and O. Cappé, [*The KL-UCB Algorithm for Bounded Stochastic Bandits and Beyond*](https://proceedings.mlr.press/v19/garivier11a/garivier11a.pdf),
  COLT 2011, PMLR 19, §2 (p. 362) for the independent bounded rewards and divergence,
  §6 (pp. 370–371) for the mean of the first $s$ rewards of an arm, $d^+$ and the cutoff,
  and Lemma 8 (p. 372) for the strict inequality inside the sum and the power bound.
  Here $p=\mu_a$ and $q=\mu_1$. This page takes $q<1$ and $n\ge3$ to keep the divergence
  finite and the cutoff nonnegative. The proof sums exponential bounds for the upper tail
  of the empirical mean; see also Appendix A, Lemma 9 and the exponential moment argument
  on pp. 374–376.
