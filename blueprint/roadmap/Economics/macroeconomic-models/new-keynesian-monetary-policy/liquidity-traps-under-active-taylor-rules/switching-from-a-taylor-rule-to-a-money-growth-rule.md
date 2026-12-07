# Switching from a Taylor rule to a money growth rule

In the setting of [money growth rule under Ricardian fiscal policy](money-growth-rule-under-ricardian-fiscal-policy.md), with $h(m) = u_m(y, m)/u_c(y, m)$, let the Taylor rule $R$ and the steady states $\pi^* > \pi^L$ be as in
[inflation dynamics near the two steady states](inflation-dynamics-near-the-two-steady-states.md): $R$ is continuously differentiable with $R' > 0$, $f(\pi) = R(\pi) - \pi - r$, $f(\pi^*) = 0$ with $R'(\pi^*) > 1$, and $\pi^L$ is the largest zero
of $f$ below $\pi^*$. Suppose that for every $m > 0$ the equation $R(\pi) = h(m)$ has a solution $\pi(m)$, and that $m^*$ and $m^L$ with $\pi(m^*) = \pi^*$ and $\pi(m^L) = \pi^L$ exist. Under the Taylor rule
and under money growth at rate $\mu$, real balances follow, respectively,

$$\dot m = F_R(m) = -\frac{u_c(y, m)}{u_{cm}(y, m)}f(\pi(m)),\qquad \dot m = F_\mu(m) = \frac{r + \mu - h(m)}{1/m + u_{cm}(y, m)/u_c(y, m)} .$$

1. $\pi(m)$ is unique, continuous and strictly decreasing, so $m^* < m^L$, and $F_R > 0$ on $(m^*, m^L)$.
2. The money-rule steady state $\hat m$, with $h(\hat m) = r + \mu$, exists in $(m^*, m^L)$ if and only if $\pi^L < \mu < \pi^*$.
3. If $\pi^L < \mu < \pi^*$, there is $\tilde m \in (\hat m, m^L)$ with $F_R(\tilde m) = F_\mu(\tilde m)$, so the switched right side, $F_R$ for $m \le \tilde m$ and $F_\mu$ for $m > \tilde m$, is continuous.
4. If moreover $m^*$ is the only zero of $F_R$ in $(0, \tilde m]$, then $m^*$ is the only steady state of the switched equation, and every solution of it with $m(0) > m^*$ that is defined on $[0, \infty)$
    eventually exceeds $\tilde m$ and tends to $\infty$.

*Proof.*

- *Part 1.* $h$ is strictly decreasing by the linked money-rule page, and $R$ is continuous and strictly increasing, so $\pi(m) = R^{-1}(h(m))$ is unique, continuous and strictly decreasing.
    Hence $\pi^L < \pi^*$ gives $m^* < m^L$. On $(\pi^L, \pi^*)$, $f$ has no zero, and $f < 0$ just below $\pi^*$ because $f'(\pi^*) > 0$; so $f < 0$ on that interval. For $m \in (m^*, m^L)$, $\pi(m)$ lies in it,
    and $u_c, u_{cm} > 0$ give $F_R(m) > 0$.
- *Part 2.* $h(m^*) = r + \pi^*$ and $h(m^L) = r + \pi^L$, and $h$ is strictly decreasing, so $h(\hat m) = r + \mu$ has a solution in $(m^*, m^L)$ if and only if $r + \pi^L < r + \mu < r + \pi^*$.
- *Part 3.* Put $G = F_R - F_\mu$, continuous on $[\hat m, m^L]$. By part 1, $G(\hat m) = F_R(\hat m) > 0$, and $G(m^L) = -F_\mu(m^L) < 0$ since $m^L > \hat m$. The intermediate value theorem gives $\tilde m$.
- *Part 4.* The switched right side vanishes on $(0, \tilde m]$ only at $m^*$, by hypothesis, and is $F_\mu > 0$ on $(\tilde m, \infty)$, as $\tilde m > \hat m$. It is positive on $(m^*, \infty)$, so a solution starting
    there increases. If it stayed bounded it would converge to a steady state above $m^*$, and there is none; so it is unbounded, exceeds $\tilde m$, and tends to $\infty$. $\square$

The source chooses $\mu$ and $\tilde m$ this way so that the target $m^*$ is the unique steady state, with the Taylor rule in force near it and continuous real balances and their
time derivative, and therefore continuous inflation. It concludes that, with $\mu \ge 0$ and the bounded public debt of
[money growth rule with bounded public debt](money-growth-rule-with-bounded-public-debt.md), the explosive paths of part 4 are not equilibria, so the liquidity trap is ruled out; that conclusion rests on the
transversality condition, on that page's hypothesis, and on the source's equilibrium definition for the switched regime, and is not stated here.

## Depends on

- [Money growth rule under Ricardian fiscal policy](money-growth-rule-under-ricardian-fiscal-policy.md)
- [Inflation dynamics near the two steady states](inflation-dynamics-near-the-two-steady-states.md)

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Sources

- J. Benhabib, S. Schmitt-Grohé and M. Uribe, "Avoiding liquidity traps", *Journal of Political Economy* 110(3):535–563, 2002, <https://doi.org/10.1086/339713>, Section VI.B.1, equations (30), (34) and (35), Figure 4 and footnotes 16–17 (printed pp.553–558).
