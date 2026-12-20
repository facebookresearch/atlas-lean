# Empty neighborhoods and inverse counts

Let $P,Q$ be Borel probability laws on $[0,1]$. Take independent covariates, $n_P$ of law $P$
and $n_Q$ of law $Q$, where $n_P,n_Q$ are nonnegative integers and $n_P+n_Q\ge 1$. Fix $x\in[0,1]$
and $h>0$. Write $N_h(x)$ for the number in the closed ball $B(x,h)$ and put
$p=P(B(x,h))$, $q=Q(B(x,h))$.

The probability of an empty ball and the mean reciprocal count on nonempty balls satisfy

$$
\begin{aligned}
\Pr(N_h(x)=0)&=(1-p)^{n_P}(1-q)^{n_Q}\le\frac{1}{n_Pp+n_Qq},\\
\mathbb E\!\left[\frac{\mathbf 1_{\{N_h(x)>0\}}}{N_h(x)}\right]&\le\frac{4}{n_Pp+n_Qq}.
\end{aligned}
$$

An absent sample contributes a factor of one to the product. The random fraction is zero at
count zero; a zero denominator on the right gives $+\infty$.

## Depends on

- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Local averaging with a uniform kernel](local-average.md)
- [Expected value of a random variable](../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)

## Proof depends on

- [Reciprocal of a sum of binomial counts](reciprocal-count.md) for positive sample sizes and $0<p,q<1$.

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §2.1, Assumption 2, §2.2 (sample mixture), and §4.1, (11)–(12) and footnote 3, in the unit interval setting of §2.3.
