# Monetary steady state with alternating markets

In the setting of [bargaining with a linear value of money](bargaining-with-a-linear-value-of-money.md), let $\alpha\sigma \in (0, 1]$ be the probability that an agent is a buyer in a single-coincidence day meeting. The
money supply grows at the constant rate $\tau$ through lump-sum transfers at night, and the nominal interest rate $i$ is given by $1 + i = (1 + \tau)/\beta$. A monetary steady state is a
quantity $q \in (0, q^*)$ satisfying the source's steady-state condition

$$\frac{u'(q)}{z'(q)} = 1 + \frac{i}{\alpha\sigma} .$$

1. *Full buyer power.* Suppose $\theta = 1$, so $z = c$, and $u'(0) = \infty$. For every $i > 0$ there is exactly one monetary steady state $q(i) \in (0, q^*)$. It satisfies
   $q(i) \to q^*$ as $i \to 0$.

2. *Partial buyer power.* If $\theta < 1$, then $u'(q^*)/z'(q^*) < 1$. So no $i \ge 0$ makes $q^*$ satisfy the steady-state condition, and the efficient quantity is not a steady state even at the Friedman
   rule $i = 0$.

*Proof.*

*Part 1.* With $z = c$, the ratio $u'/c'$ is continuous and strictly decreasing on $(0, q^*]$, since $u'' < 0 \le c''$. It tends to $\infty$ at $0$ and equals $1$ at $q^*$. For $i > 0$ the right-hand side
exceeds $1$, so there is exactly one solution in $(0, q^*)$, and it decreases as $i$ increases. As $i \to 0$ the right-hand side tends to $1$, so $q(i) \to q^*$.

*Part 2.* At $q^*$, $u' = c'$, so $D = u'$ in the formula for $z'$ of the bargaining page. Then

$$z'(q^*) = u'(q^*) + \frac{\theta(1-\theta)[u(q^*) - c(q^*)][c''(q^*) - u''(q^*)]}{u'(q^*)} .$$

For $\theta \in (0, 1)$ the second term is positive, since $u(q^*) > c(q^*)$ and $c'' - u'' > 0$. Hence $z'(q^*) > u'(q^*)$, and $u'(q^*)/z'(q^*) < 1 \le 1 + i/(\alpha\sigma)$. $\square$

The source derives the steady-state condition as its equations (19), (21) and (22), from the difference equation (18), whose derivation is held. It states the
uniqueness for $\theta = 1$ and the failure to reach $q^*$ for $\theta < 1$ in the text. Its comparative statics in $\theta$, $\alpha$, $\sigma$ and $\beta$ are cited to a working paper and are not stated here.
Its welfare-cost-of-inflation calibration (Section V) is held. The proofs are this page's own.

## Depends on

- [Bargaining with a linear value of money](bargaining-with-a-linear-value-of-money.md)

## Proof depends on

- [Bargaining with a linear value of money](bargaining-with-a-linear-value-of-money.md)

## Sources

- R. Lagos and R. Wright, "A unified framework for monetary theory and policy analysis", *Journal of Political Economy* 113(3):463–484, 2005, <https://doi.org/10.1086/429804>, Sections III–IV, equations (18)–(22) and the discussion after them (printed pp.472–474).
