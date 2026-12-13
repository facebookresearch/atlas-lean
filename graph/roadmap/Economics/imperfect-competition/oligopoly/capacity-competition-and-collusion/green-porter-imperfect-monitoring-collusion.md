# Green–Porter collusion under imperfect monitoring

Firms that see only noisy prices can sustain collusion with trigger strategies, at the cost of price wars that occur on the equilibrium path. Precisely, in the [Green–Porter repeated oligopoly model](green-porter-repeated-oligopoly-model.md), fix collusive outputs $q^*$, a trigger price $\bar p\gt 0$, and a punishment length $T\ge2$, and let $\Phi(Q)=F\big(\bar p/P(Q)\big)$ be the probability that a normal period with total output $Q\in[0,n\bar q]$ starts a reversionary episode. If all firms other than $i$ follow the trigger strategy profile and firm $i$ produces $q_i$ in every normal period, its value at the start of a normal period is

$$V_i(q_i,q^*_{-i})=\frac{\pi_i(q_i,q^*_{-i})+\Phi(Q)\,\frac{\beta-\beta^T}{1-\beta}\,\pi^c_i}{1-\beta+(\beta-\beta^T)\,\Phi(Q)},\qquad Q=q_i+\sum_{j\ne i}q^*_j.$$

1. The trigger strategy profile is a perfect public equilibrium if and only if $q^*_i\in\arg\max_{0\le q_i\le\bar q}V_i(q_i,q^*_{-i})$ for every firm $i$.
2. Suppose $q^*\in(0,\bar q)^n$, each $V_i(\cdot,q^*_{-i})$ is concave on $[0,\bar q]$, and for every $i$

    $$\big(1-\beta+(\beta-\beta^T)\Phi(Q^*)\big)\frac{\partial\pi_i}{\partial q_i}(q^*)=(\beta-\beta^T)\,\Phi'(Q^*)\big(\pi_i(q^*)-\pi^c_i\big),\qquad Q^*=\sum_jq^*_j.$$

    Then the trigger strategy profile is a perfect public equilibrium. This part is a consequence of part 1: the displayed equation is equivalent to Green and Porter's first-order condition $\frac{\partial V_i}{\partial q_i}(q^*)=0$, and concavity of $V_i(\cdot,q^*_{-i})$ makes this first-order condition at the interior point $q^*_i$ sufficient for $q^*_i$ to maximize $V_i(\cdot,q^*_{-i})$ on $[0,\bar q]$, which is the condition of part 1.
3. Since $\bar p\gt 0$ and $F$ has positive density on $(0,\infty)$, $0\lt \Phi(Q^*)\lt 1$, so whenever the trigger strategy profile is a perfect public equilibrium, reversionary episodes occur with probability one and recur infinitely often along the equilibrium path, although no firm ever deviates.

## Depends on

- [Green–Porter repeated oligopoly model](green-porter-repeated-oligopoly-model.md)

## Expansion

1. **Reversionary periods.** Their length does not depend on prices, so playing the static Cournot output, a static best response, is optimal there.
2. **Value recursion.** In a normal period, firm $i$ earns $\pi_i$; with probability $1-\Phi$ the next period is normal, and with probability $\Phi$ it earns $\pi^c_i$ for $T-1$ periods and then returns to normal:

    $$V_i=\pi_i+\beta(1-\Phi)V_i+\Phi\Big(\sum_{k=1}^{T-1}\beta^k\pi^c_i+\beta^TV_i\Big).$$

    Solving gives the displayed formula.
3. **Stationary deviations suffice.** Normal periods form a stationary decision problem for firm $i$, and rivals' outputs depend only on public prices, so by the one-shot deviation principle the profile is a perfect public equilibrium exactly when $q^*_i$ maximizes $V_i(\cdot,q^*_{-i})$.
4. **First-order condition.** Write $V_i=N/M$ with $M=1-\beta+(\beta-\beta^T)\Phi$. Then $\partial V_i/\partial q_i=0$ if and only if $N'M-NM'=0$, and using $(1-\beta)\cdot\frac{\beta-\beta^T}{1-\beta}=\beta-\beta^T$ this is exactly the displayed equation of part 2. A concave function on $[0,\bar q]$ with zero derivative at an interior point is maximized there, so part 1 applies.
5. **Recurrent price wars.** Since $F$ has positive density on $(0,\infty)$ and $\bar p,P(Q^*)\gt 0$, each normal period triggers reversion independently with probability $\Phi(Q^*)\in(0,1)$; the Borel–Cantelli lemma gives infinitely many episodes almost surely.

## Sources

- Edward J. Green and Robert H. Porter, "Noncooperative Collusion under Imperfect Price Information", *Econometrica* 52(1):87–100, 1984, [doi:10.2307/1911462](https://doi.org/10.2307/1911462), Section 2: the value of a normal period (equation (3)), the equilibrium condition (equation (4)), and the first-order condition (equations (5)–(6)).
