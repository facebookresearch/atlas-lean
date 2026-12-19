# Limits of the log-return moments in the Cox–Ross–Rubinstein tree

Let $\sigma > 0$, $T > 0$ and $r$ be real numbers. For $n \ge 1$ put $u_n = e^{\sigma\sqrt{T/n}}$,
$d_n = 1/u_n$ and $R_n = e^{rT/n}$, let $p_n = (R_n - d_n)/(u_n - d_n)$ be the
[risk-neutral up probability](rn-prob.md) and let $p'_n = p_n u_n / R_n$. Since $\sigma > 0$,
$u_n \ne d_n$, so $p_n$ and $p'_n$ are defined for every $n \ge 1$, whether or not
$d_n < R_n < u_n$. Then, as $n \to \infty$,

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

If the number $J$ of up moves in the $n$-period tree has the binomial law with parameters $n$ and
$q$, the terminal log return $\log(S_n / S_0) = J \log u_n + (n - J) \log d_n$ has mean
$n(q \log u_n + (1 - q) \log d_n)$ and variance $n q (1 - q)(\log u_n - \log d_n)^2$. The four
limits are those of this mean and variance for $q = p_n$ and for $q = p'_n$.

## Depends on

- [Risk-neutral up probability of the binomial model](rn-prob.md)

## Proof depends on

None.

## Sources

- Notes for lecture 8 of *SF2701 Financial Mathematics, basic course*, KTH Royal Institute of
  Technology, spring 2014 (course taught by C. Landén; PDF file of 24 April 2014), Section 1.3,
  step 3, p. 6, <https://www.math.kth.se/matstat/gru/sf2701/2014/lecture8.pdf>: the four limits, as the
  mean and variance of the log terminal stock price under the two binomial laws, in a tree with
  $n$ periods per unit of time, $u_n = e^{\sigma/\sqrt n}$, $d_n = 1/u_n$ and gross return
  $e^{r/n}$ per period. The change of time unit is this page's own: measuring time in units of $T$
  (volatility $\sigma\sqrt T$, interest rate $rT$, maturity $1$) turns that tree and its limits
  into the ones above.
