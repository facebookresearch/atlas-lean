# Kocherlakota bubbles and debt constraints

In infinite-horizon economies with finitely many infinitely lived agents, an asset in positive supply can trade above its fundamental value only if some agent's short-sale constraint binds at infinitely many dates.

**Setting.** Agents $i=1,\dots,I$ have utility $\sum_{t\ge0}\beta^t u_i(c_{it})$ with $\beta\in(0,1)$ and $u_i$ strictly increasing, strictly concave and $C^1$ on $(0,\infty)$, and endowments $e_{it}>0$. One asset in unit supply pays dividends $d_t\ge0$ and trades at ex-dividend price $q_t>0$; holdings obey the short-sale constraint $\theta_{it}\ge0$, and $\sum_i\theta_{it}=1$. Define the asset's discount factors by $\pi_0=1$ and $\pi_{t+1}=\pi_t q_t/(q_{t+1}+d_{t+1})$, so the asset is priced as in the [Rational bubble](rational-bubble.md) definition with bubble $b_0=\lim_{T\to\infty}\pi_T q_T$. Assume each agent's optimal plan satisfies the Euler inequality $q_tu_i'(c_{it})\ge\beta u_i'(c_{i,t+1})(q_{t+1}+d_{t+1})$, with equality when $\theta_{it}>0$, and the transversality condition $\lim_{T\to\infty}\beta^Tu_i'(c_{iT})q_T\theta_{iT}=0$.

**Theorem (Kocherlakota 1992).** If $b_0>0$, then there are infinitely many dates $t$ at which $\theta_{it}=0$ for some agent $i$ whose Euler relation holds as a strict inequality, i.e. some short-sale constraint binds infinitely often.

## Expansion

- Suppose that from some date $T_0$ on, every Euler relation holds with equality.
- Then $\beta^tu_i'(c_{it})=\lambda_i\pi_t$ for $t\ge T_0$ with constants $\lambda_i>0$, by iterating the equalities.
- Summing the transversality conditions weighted by $1/\lambda_i$ and using $\sum_i\theta_{iT}=1$ gives $\pi_Tq_T\to0$, i.e. $b_0=0$, a contradiction.

## Depends on

- [Rational bubble](rational-bubble.md)

## Proof depends on

- [Rational bubble](rational-bubble.md)
- [Euler equation and transversality](../../recursive-dynamic-programming/euler-equation-and-transversality.md)

## Sources

- [Kocherlakota (1992), Bubbles and constraints on debt accumulation, Journal of Economic Theory 57(1), 245-256](https://doi.org/10.1016/s0022-0531(05)80052-3)
