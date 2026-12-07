# Money growth rule under Ricardian fiscal policy

Let $y > 0$ and $r > 0$, and let $u(c, m)$ be a twice continuously differentiable utility of consumption and real balances, increasing in both arguments, with
$u_{mm} < 0$ and $u_{cm} > 0$. Put $h(m) = u_m(y, m)/u_c(y, m)$, the nominal interest rate at which households hold real balances $m$ when consuming $y$. Let money grow at a constant rate
$\mu > -r$, and consider the source's real-balance equation

$$\dot m = \frac{r + \mu - h(m)}{1/m + u_{cm}(y, m)/u_c(y, m)},\qquad m > 0 .$$

1. $h$ is strictly decreasing, so there is at most one steady state $\hat m$, with $h(\hat m) = r + \mu$; if it exists, $\dot m > 0$ for $m > \hat m$ and $\dot m < 0$ for $m < \hat m$.
2. If $\hat m$ exists, every solution with $m(0) > \hat m$ that is defined on $[0, \infty)$ is strictly increasing with $m(t) \to \infty$, and along it the nominal interest rate $h(m(t))$ decreases to
    $\lim_{m\to\infty}h(m)$.

*Proof.*

- *Part 1.* $h' = (u_{mm}u_c - u_mu_{cm})/u_c^2 < 0$, since $u_{mm} < 0$ and $u_m, u_c, u_{cm} > 0$. The denominator of the equation is positive, so the sign of $\dot m$ is that of $r + \mu - h(m)$.
- *Part 2.* A solution starting above $\hat m$ cannot reach the rest point $\hat m$, so it stays above it and increases. If it were bounded it would converge to a rest point above $\hat m$, and
    there is none. So $m(t) \to \infty$, and $h(m(t))$ decreases to the limit of $h$, which exists because $h$ is monotone and positive. $\square$

The source derives the equation as its (28) from the household's optimality conditions, the market-clearing condition $c = y$ and the money growth rule, and
states that under its Ricardian fiscal rule each such solution is a perfect-foresight equilibrium, real balances being a jump variable; that derivation
and that fact are taken from the source as given. It describes the resulting path as one in which the nominal interest rate approaches zero; under its
maintained assumption the limit above is at most $R(\pi^L)$, and it is zero when $h(m) \to 0$. The proofs above are this page's own.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Benhabib, S. Schmitt-Grohé and M. Uribe, "Avoiding liquidity traps", *Journal of Political Economy* 110(3):535–563, 2002, <https://doi.org/10.1086/339713>, Section II.A, Section VI.A, equations (26)–(28), Figure 2 and footnotes 12–14 (printed pp.540–541 and 550–552).
