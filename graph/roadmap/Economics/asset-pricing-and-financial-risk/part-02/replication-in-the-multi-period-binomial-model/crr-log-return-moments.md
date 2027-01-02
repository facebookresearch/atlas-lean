# Limits of the log-return moments in the Cox–Ross–Rubinstein tree

Let $\sigma > 0$, $T > 0$ and $r$ be real numbers. For $n \ge 1$ put $u_n = e^{\sigma\sqrt{T/n}}$,
$d_n = 1/u_n$ and $R_n = e^{rT/n}$, let $p_n = (R_n - d_n)/(u_n - d_n)$ be the
[risk-neutral up probability](rn-prob.md) and let $p'_n = p_n u_n / R_n$. Since $\sigma > 0$,
$u_n \ne d_n$, so $p_n$ and $p'_n$ are real numbers defined for every $n \ge 1$, whether or not
$d_n < R_n < u_n$; they need not lie in $[0, 1]$. The following limits, as $n \to \infty$, are
limits of these real expressions:

$$
n\bigl(p_n \log u_n + (1 - p_n) \log d_n\bigr) \to \Bigl(r - \frac{\sigma^2}{2}\Bigr) T,
\qquad
n\bigl(p'_n \log u_n + (1 - p'_n) \log d_n\bigr) \to \Bigl(r + \frac{\sigma^2}{2}\Bigr) T,
$$

$$
n\, p_n (1 - p_n) (\log u_n - \log d_n)^2 \to \sigma^2 T,
\qquad
n\, p'_n (1 - p'_n) (\log u_n - \log d_n)^2 \to \sigma^2 T.
$$

Binomial interpretation. Let $S_0 > 0$, let $n \ge 1$ and $q \in [0, 1]$, let the number $J$ of
up moves in the $n$-period tree have the binomial law with parameters $n$ and $q$, and let
$S_n = S_0 u_n^J d_n^{n-J}$ be the [stock price](price.md) after these $n$ moves. The log return
$\log(S_n/S_0) = J \log u_n + (n - J) \log d_n$ and the log price $\log S_n$ differ by the constant
$\log S_0$, so

$$
\mathbb{E}[\log S_n] - \log S_0 = n\bigl(q \log u_n + (1 - q) \log d_n\bigr),
\qquad
\operatorname{Var}(\log S_n) = \operatorname{Var}(\log(S_n/S_0)) = n q (1 - q) (\log u_n - \log d_n)^2,
$$

the variance by the [variance of the binomial law](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-id-map-cast-binomial.md).
For each $n$ with $d_n < R_n < u_n$, both $p_n$ and $p'_n$ lie in $(0, 1)$ (for $p'_n$ because
$1 - p'_n = d_n (1 - p_n)/R_n$), and the expressions in the four limits are, along these $n$, the
mean of $\log S_n$ minus $\log S_0$ and the variance of $\log S_n$ for $q = p_n$ and for
$q = p'_n$.

## Depends on

- [Risk-neutral up probability of the binomial model](rn-prob.md)
- [Stock price at a node of the binomial tree](price.md)
- [Variance of the binomial law](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-id-map-cast-binomial.md)

## Proof depends on

- [Variance of a binomial random variable](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-of-has-law-binomial.md)
- [Second-order Taylor remainder bound for the exponential](../../../../Probability/central-limit-theorems/de-moivre-laplace-theorem/exp-taylor2-err.md), used for real arguments

## Sources

- Notes for lecture 8 of *SF2701 Financial Mathematics, basic course*, KTH Royal Institute of
  Technology, spring 2014 (course taught by C. Landén; PDF file of 24 April 2014), Section 1.3,
  <https://www.math.kth.se/matstat/gru/sf2701/2014/lecture8.pdf>, in a tree with $n$ periods per
  unit of time, $u_n = e^{\sigma/\sqrt n}$, $d_n = 1/u_n$ and gross return $e^{r/n}$ per period:
  step 3, p. 6, the mean and variance of the log terminal stock price under the two binomial
  laws, the means minus $\log S_0$ tending to $(r \mp \sigma^2/2)$ times the maturity and the
  variances to $\sigma^2$ times the maturity, the first limit derived from the second-order
  expansion of the exponential; step 2, p. 5, the terminal stock price $S_0 u_n^Y d_n^{N-Y}$,
  where $N$ is the number of periods up to maturity and $Y$ is binomial with $N$ trials; step 1,
  p. 5, the identity giving $1 - p'_n$. The change
  of time unit is this page's own: measuring time in units of $T$ (volatility $\sigma\sqrt T$,
  interest rate $rT$, maturity $1$) turns that tree and its limits into the ones above. Reading the
  four limits as limits of real expressions defined for every $n$, whether or not $p_n$ and
  $p'_n$ lie in $[0, 1]$, is also this page's own.
