# Green–Porter collusion under imperfect monitoring

Firms that see only noisy prices can sustain collusion with trigger strategies, at the cost of price wars that occur on the equilibrium path. Precisely, in the [Green–Porter repeated oligopoly model](green-porter-repeated-oligopoly-model.md), fix collusive outputs $q^*$, a trigger price $\bar p\gt 0$, and a punishment length $T\ge2$, and assume that every firm strictly prefers the collusive profile to the Cournot profile:

$$\pi_i(q^*)\gt \pi^c_i\qquad\text{for every firm }i.$$

Let $\Phi(Q)=F\big(\bar p/P(Q)\big)$ be the probability that a normal period with total output $Q\in[0,n\bar q]$ starts a reversionary episode. Suppose all firms other than $i$ follow the trigger strategy profile, and firm $i$ produces $q_i$ in every normal period and its Cournot output $q^c_i$ in every reversionary period. Then its expected discounted profit from the start of a normal period is

$$V_i(q_i,q^*_{-i})=\frac{\pi_i(q_i,q^*_{-i})+\Phi(Q)\,\frac{\beta-\beta^T}{1-\beta}\,\pi^c_i}{1-\beta+(\beta-\beta^T)\,\Phi(Q)},\qquad Q=q_i+\sum_{j\ne i}q^*_j.$$

1. The trigger strategy profile is a Nash equilibrium in price-history strategies if and only if $q^*_i\in\arg\max_{0\le q_i\le\bar q}V_i(q_i,q^*_{-i})$ for every firm $i$.
2. Suppose $q^*\in(0,\bar q)^n$, each $V_i(\cdot,q^*_{-i})$ is concave on $[0,\bar q]$, and for every $i$

    $$\big(1-\beta+(\beta-\beta^T)\Phi(Q^*)\big)\frac{\partial\pi_i}{\partial q_i}(q^*)=(\beta-\beta^T)\,\Phi'(Q^*)\big(\pi_i(q^*)-\pi^c_i\big),\qquad Q^*=\sum_jq^*_j.$$

    Then the trigger strategy profile is a Nash equilibrium in price-history strategies. This part is a consequence of part 1: the displayed equation is equivalent to Green and Porter's first-order condition $\frac{\partial V_i}{\partial q_i}(q^*)=0$, and concavity of $V_i(\cdot,q^*_{-i})$ makes this first-order condition at the interior point $q^*_i$ sufficient for $q^*_i$ to maximize $V_i(\cdot,q^*_{-i})$ on $[0,\bar q]$, which is the condition of part 1.
3. Along the path of the trigger strategy profile, reversionary episodes start infinitely often with probability one, although no firm ever deviates. They are genuine price wars: total Cournot output exceeds total collusive output, $\sum_jq^c_j\gt Q^*$, so the expected price $P\big(\sum_jq^c_j\big)$ in a reversionary period is strictly below the expected price $P(Q^*)$ in a normal period, and every firm earns strictly less in it.

## Depends on

- [Green–Porter repeated oligopoly model](green-porter-repeated-oligopoly-model.md)

## Proof depends on

- [Second Borel–Cantelli lemma](../../../../Probability/foundations/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md)

## Expansion

1. **Reversionary periods.** The length of a reversionary episode and the date at which play returns to normal do not depend on prices or outputs during the episode. So in a reversionary period firm $i$'s output affects only its current expected profit, against rivals producing $q^c_{-i}$, and $q^c_i$ maximizes that profit because $q^c$ is a static Cournot equilibrium. Fixing the reversionary output at $q^c_i$ in $V_i$ therefore loses nothing: $V_i(q_i,q^*_{-i})$ is also the best value firm $i$ can obtain over all outputs in reversionary periods while producing $q_i$ in normal periods.
2. **Value recursion.** In a normal period, firm $i$ earns $\pi_i$; with probability $1-\Phi$ the next period is normal, and with probability $\Phi$ it earns $\pi^c_i$ for $T-1$ periods and then returns to normal:

    $$V_i=\pi_i+\beta(1-\Phi)V_i+\Phi\Big(\sum_{k=1}^{T-1}\beta^k\pi^c_i+\beta^TV_i\Big).$$

    Solving gives the displayed formula.
3. **Stationary deviations suffice.** Against the rivals' trigger strategies, firm $i$ faces a discounted Markov decision problem with $T$ states: normal, and the $k$-th period of a reversionary episode for $k=1,\dots,T-1$. Its rewards are bounded, its action set $[0,\bar q]$ is compact, and its transitions depend only on its current output and the current shock: from the normal state, an episode starts with probability $\Phi(q_i+\sum_{j\ne i}q^*_j)$, and the reversionary states move deterministically. The state is a function of the price history, so every price-history strategy of firm $i$ is a policy of this problem with the same expected discounted profit. Suppose $q^*_i$ maximizes $V_i(\cdot,q^*_{-i})$. Then the stationary policy that plays $q^*_i$ in the normal state and $q^c_i$ in reversionary states satisfies the Bellman optimality equation. In reversionary states this is step 1. In the normal state, if some $r$ gave a strictly larger one-period-deviation value, the policy improvement inequality would give $V_i(r,q^*_{-i})\gt V_i(q^*_i,q^*_{-i})$. Because $\beta\lt 1$ and rewards are bounded, a stationary policy satisfying the Bellman equation is optimal among all history-dependent policies, so no price-history strategy does better. Conversely, for each $r$ the stationary policy that produces $r$ in normal periods and $q^c_i$ in reversionary periods is a price-history strategy with value $V_i(r,q^*_{-i})$, so a Nash equilibrium requires $V_i(r,q^*_{-i})\le V_i(q^*_i,q^*_{-i})$ for all $r$. This proves part 1.
4. **First-order condition.** Write $V_i=N/M$ with $M=1-\beta+(\beta-\beta^T)\Phi$. Then $\partial V_i/\partial q_i=0$ if and only if $N'M-NM'=0$, and using $(1-\beta)\cdot\frac{\beta-\beta^T}{1-\beta}=\beta-\beta^T$ this is exactly the displayed equation of part 2. A concave function on $[0,\bar q]$ with zero derivative at an interior point is maximized there, so part 1 applies.
5. **Price wars.** Write $Q^c=\sum_jq^c_j$ and $Q^c_{-i}=Q^c-q^c_i$. Since $q^c_i$ is a best reply to $q^c_{-i}$, $\pi_i(q^c)\ge\pi_i(q^*_i,q^c_{-i})$, so strict profit dominance gives $\pi_i(q^*_i,q^*_{-i})\gt\pi_i(q^*_i,q^c_{-i})$. The two profiles differ only in rivals' outputs, so $q^*_iP(Q^*)\gt q^*_iP(q^*_i+Q^c_{-i})$; hence $q^*_i\gt 0$ and, as $P$ is decreasing, $Q^*-q^*_i\lt Q^c_{-i}$. Summing over $i$ gives $(n-1)Q^*\lt(n-1)Q^c$, so $Q^*\lt Q^c$ and $P(Q^c)\lt P(Q^*)$.
6. **Recurrence.** On the path of the profile every normal period has total output $Q^*$ and starts an episode exactly when $\theta_t\lt\bar p/P(Q^*)$, which has probability $\Phi(Q^*)$; since $\bar p,P(Q^*)\gt 0$ and $F$ has a positive density on $(0,\infty)$, $0\lt\Phi(Q^*)\lt 1$. Every episode ends after $T-1$ periods, so there are infinitely many normal dates $\tau_1\lt\tau_2\lt\cdots$. Let $A_k$ be the event that the normal period $\tau_k$ starts an episode. Each event $\{\tau_k=t\}$, and each event determined by $A_1,\dots,A_{k-1}$ intersected with it, depends only on $\theta_0,\dots,\theta_{t-1}$, while $\theta_t$ is independent of these shocks with distribution $F$. Hence $\mathbb P(A_k\mid A_1,\dots,A_{k-1})=\Phi(Q^*)$ whatever happened before, so the events $A_k$ are independent with $\sum_k\mathbb P(A_k)=\infty$, and the second Borel–Cantelli lemma shows that infinitely many of them occur almost surely.

## Sources

- Edward J. Green and Robert H. Porter, *Noncooperative Collusion under Imperfect Price Information*, *Econometrica* 52(1):87–100, 1984, [doi:10.2307/1911462](https://doi.org/10.2307/1911462), Section 2: the assumption that each firm's normal-period expected profit exceeds its Cournot profit, stated before equation (2), and the value of a normal period, equations (2)–(3), on p. 92; the Nash equilibrium condition (4) in price-history strategies and the first-order condition (5)–(6) on p. 93.
