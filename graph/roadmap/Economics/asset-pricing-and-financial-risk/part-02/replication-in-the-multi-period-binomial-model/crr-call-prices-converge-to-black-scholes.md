# Cox–Ross–Rubinstein prices converge to the Black–Scholes price

Let $S_0 > 0$, $K > 0$, $T > 0$, $\sigma > 0$ and $r$ be real numbers. For $n \ge 1$ take
$u_n = e^{\sigma\sqrt{T/n}}$, $d_n = 1/u_n$ and $R_n = e^{rT/n}$. Then $u_n > R_n > d_n$ for every
$n > r^2 T / \sigma^2$, and for these $n$ let $C_n$ be the
[Cox–Ross–Rubinstein call price](cox-ross-rubinstein-call-price.md) in the $n$-period binomial model
with initial stock price $S_0$, up and down factors $u_n$ and $d_n$, gross riskless return $R_n$
per period and strike $K$. As $n \to \infty$, $C_n$ converges to the
[Black–Scholes call price](../../part-01/black-scholes-formula/black-scholes-call.md)
$S_0 \Phi(d_1) - K e^{-rT} \Phi(d_2)$, where $\Phi$ is the standard normal distribution function,
$d_1 = (\log(S_0/K) + (r + \sigma^2/2) T)/(\sigma\sqrt T)$ and $d_2 = d_1 - \sigma\sqrt T$.

## Depends on

- [Cox–Ross–Rubinstein call price](cox-ross-rubinstein-call-price.md)
- [Black–Scholes price of a European call](../../part-01/black-scholes-formula/black-scholes-call.md)

## Proof depends on

- [Limits of the log-return moments in the Cox–Ross–Rubinstein tree](crr-log-return-moments.md)
- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Lindeberg condition for a triangular array](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-condition-triangular.md)
- [Convergence in distribution through bounded continuous functions](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)
- [Convergence to a continuous distribution function is uniform](../../../../Probability/distributions/distribution-functions/uniform-convergence-of-distribution-functions/convergence-to-a-continuous-distribution-function-is-uniform.md)
- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Continuity of the Gaussian distribution function](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/continuous-cdf-gaussian-real.md)
- [Symmetry of the standard normal distribution function](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/cdf-gaussian-real-neg.md)

## Sources

- J. C. Cox, S. A. Ross and M. Rubinstein, "Option pricing: a simplified approach", *Journal of
  Financial Economics* 7(3):229–263, 1979,
  [DOI:10.1016/0304-405X(79)90015-1](https://doi.org/10.1016/0304-405X(79)90015-1) (not read; unverified).
- Notes for lecture 8 of *SF2701 Financial Mathematics, basic course*, KTH Royal Institute of
  Technology, spring 2014 (course taught by C. Landén; PDF file of 24 April 2014), Section 1.3,
  pp. 4–7, <https://www.math.kth.se/matstat/gru/sf2701/2014/lecture8.pdf>: the convergence of the
  binomial call prices to the Black–Scholes price, in a tree with $n$ periods per unit of time,
  $u_n = e^{\sigma/\sqrt n}$, $d_n = 1/u_n$ and gross return $e^{r/n}$ per period. The change of
  time unit is this page's own: measuring time in units of $T$ (volatility $\sigma\sqrt T$,
  interest rate $rT$, maturity $1$) turns that tree into the one above, with the same call prices
  and the same Black–Scholes limit.
- Y.-D. Lyuu, lecture slides "Toward the Black-Scholes Formula", National Taiwan University,
  23 March 2011, <https://www.csie.ntu.edu.tw/~lyuu/finance1/2011/20110323.pdf>: slide p. 249,
  with $u = e^{\sigma\sqrt{\tau/n}}$, $d = 1/u$ and period gross return $e^{r\tau/n}$, the
  inequalities $d < R < u$ hold once $n > r^2 \tau / \sigma^2$; slides pp. 244 and 253–255, with
  these parameters the binomial call prices converge to the Black–Scholes price.
