# Apesteguia–Ballester monotonicity of random parameter models

Apesteguia and Ballester show that random parameter models always make the probability of the safer option increase with risk aversion, while standard random utility models with CRRA utility violate this monotonicity.

**Setting.** Options are lotteries over money with all prizes greater than $1$. Utilities are CRRA, $u_\omega(z)=z^{1-\omega}/(1-\omega)$ for $\omega\ne1$ and $u_1(z)=\ln z$, with expected utility $U_\omega$. A pair $(x,y)$ is ordered if there is $\bar\omega$ with $U_\omega(x)>U_\omega(y)$ for $\omega>\bar\omega$ and $U_\omega(x)<U_\omega(y)$ for $\omega<\bar\omega$ ($x$ is the safer option). A random utility model (RUM) sets $\rho_\omega(x,\{x,y\})=F\bigl((U_\omega(x)-U_\omega(y))/\lambda\bigr)$ for a continuous, strictly increasing CDF $F$ with $F(0)=\tfrac12$ and $\lambda>0$. A random parameter model (RPM) draws $\tilde\omega\sim G_{\omega}$, a family increasing in $\omega$ in first-order stochastic dominance, and sets $\rho_\omega(x,\{x,y\})=\Pr(\tilde\omega>\bar\omega)$.

**Theorem (Apesteguia and Ballester 2018).** For every ordered pair, the RPM probability of choosing $x$ is nondecreasing in $\omega$. For the RUM, the probability of choosing $x$ exceeds $\tfrac12$ for all $\omega>\bar\omega$ but converges to $\tfrac12$ as $\omega\to\infty$; hence it is not monotone in $\omega$.

**Proof.** RPM: $\Pr(\tilde\omega>\bar\omega)$ is nondecreasing under first-order stochastic dominance. RUM: for $\omega>\max\{\bar\omega,1\}$ the difference is positive, so $F>\tfrac12$; and for $z>1$, $|z^{1-\omega}/(1-\omega)|\le1/(\omega-1)\to0$, so $U_\omega(x)-U_\omega(y)\to0$ and $\rho_\omega\to F(0)=\tfrac12$. A function above $\tfrac12$ on $(\bar\omega,\infty)$ tending to $\tfrac12$ cannot be nondecreasing there.

## Depends on

- [Random choice rule](random-choice-rule.md)

## Proof depends on

None.

## Sources

- [Monotone Stochastic Choice Models: The Case of Risk and Time Preferences](https://doi.org/10.1086/695504) — Apesteguia, J. and Ballester, M. A. (2018), Journal of Political Economy 126, 74–106.
