# Subsidy constraints and the terms of trade in the Horn–Maggi–Staiger model

In the [Horn–Maggi–Staiger model](horn-maggi-staiger-model.md), fix a state and suppose that the subsidy is constrained to a value $s$ while Home chooses the tariff $\tau$. Write Home's choice through its import volume $m$: let $p(m; s)$ be the Home consumer price that solves $d(p) - X(p + s) = m$, and $P^*(m)$ the world price at which Foreign exports $m$, $E^*(P^*(m)) = m$. Home's welfare is

$$W(m; s) = \Gamma(p) + \Pi(p + s) + \bigl(p - P^*(m)\bigr)m - (s - \sigma)X(p + s) - \gamma\,d(p), \qquad p = p(m; s),$$

the tariff being $\tau = p(m; s) - P^*(m)$. Suppose (labelled hypotheses) that $d$, $X$ and $E^*$ are twice continuously differentiable with $d' < 0$, $X' > 0$ and $E^{*\prime} > 0$ on the relevant range, and that for each $s$ in a neighborhood of $s^N = \sigma - \gamma$ Home's problem $\max_m W(m; s)$ has a unique interior solution $\hat M(s)$, with $W_{mm}(\hat M(s^N); s^N) < 0$. Foreign welfare is $W^*(P^*(m))$ with $dW^*/dp^* = E^*(p^*)$.

**Theorem.**

1. *General, first order.* $\hat M$ is differentiable at $s^N$ with $\hat M'(s^N) = 0$. Hence the world price $P^*(\hat M(s))$ and Foreign welfare have zero derivative in $s$ at $s^N$, and so does global welfare $V(s) + W^*(P^*(\hat M(s)))$, where $V(s) = W(\hat M(s); s)$. A small change of the subsidy away from its noncooperative level, with the tariff left to Home, does not change the terms of trade or Foreign welfare to first order and cannot raise global welfare to first order.
2. *Global, with linear Home demand and supply (labelled special case).* Suppose in addition that $d(p) = a - bp$ and $X(q) = e + fq$ with $b, f > 0$ on the relevant range, that for every $s$ in a set $\mathcal S$ of subsidies Home's problem has the unique interior solution described above, and that $s^N \in \mathcal S$. Then $\hat M(s) = \hat M(s^N)$ for every $s \in \mathcal S$: the world price and Foreign welfare do not depend on $s$, and global welfare under the constraint $s$ is at most its noncooperative value. Consequently, in this special case, an agreement that constrains only the subsidy, even in a state-contingent way with values in $\mathcal S$ in every state, while leaving the tariff to Home's discretion, does not raise expected global welfare above the noncooperative level.

**Proof.** Since $\Gamma'(p) = -d(p)$ and $\Pi'(q) = X(q)$, and $p_m = 1/(d' - X')$, $p_s = X'p_m$,

$$W_m = \bigl[-d + X + m - (s - \sigma)X' - \gamma d'\bigr]p_m + p - P^* - mP^{*\prime} = -(s - \sigma + \gamma)X'p_m - \gamma + p - P^* - mP^{*\prime},$$

using $m = d - X$ and $-\gamma d'p_m = -\gamma - \gamma X'p_m$. Differentiating in $s$ at fixed $m$, with $\partial_s p = X'p_m$,

$$W_{ms} = -X'p_m - (s - \sigma + \gamma)\,\partial_s\bigl[X'p_m\bigr] + X'p_m = -(s - \sigma + \gamma)\,\partial_s\bigl[X'p_m\bigr].$$

(1) At $s = s^N = \sigma - \gamma$, $W_{ms} = 0$. The first-order condition $W_m(\hat M(s); s) = 0$ and $W_{mm} < 0$ give, by the [implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md), that $\hat M$ is differentiable near $s^N$ with $\hat M'(s^N) = -W_{ms}/W_{mm} = 0$. So $\frac{d}{ds}P^*(\hat M(s)) = P^{*\prime}\hat M' = 0$ and $\frac{d}{ds}W^* = E^*\,\frac{d}{ds}P^*(\hat M(s)) = 0$ at $s^N$. By the envelope argument, $V'(s) = W_s(\hat M(s); s)$, and $W_s = 0$ at Home's unconstrained optimum, where $s^N$ is Home's noncooperative subsidy by [efficient and noncooperative policies](efficient-and-noncooperative-trade-policies.md); so global welfare has zero derivative at $s^N$.

(2) With linear $d$ and $X$, $X'p_m = f/(-b - f)$ is constant, so $W_{ms} \equiv 0$ and $W_m(m; s)$ does not depend on $s$; hence $W(m; s) = A(m) + B(s)$ for functions $A$, $B$. The maximizer of $m \mapsto W(m; s)$ is then the maximizer of $A$, the same for all $s \in \mathcal S$: $\hat M(s) = \hat M(s^N)$. The world price and Foreign welfare are therefore those of the noncooperative equilibrium, and Home's welfare under the constraint is $W(\hat M(s); s) \le \max_{m, s'}W(m; s')$, its noncooperative value. Summing, global welfare is at most its noncooperative value in every state, and taking expectations gives the last claim.

## Depends on

- [Horn–Maggi–Staiger model of trade agreements with contracting costs](horn-maggi-staiger-model.md)

## Proof depends on

- [Efficient and noncooperative policies with externalities and terms of trade](efficient-and-noncooperative-trade-policies.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete contracts", *American Economic Review* 100(1):394–419, 2010, <https://doi.org/10.1257/aer.100.1.394>: Section I.D, Proposition 1 and the explanation after it, and the Appendix, proof of Proposition 1 (the import-volume formulation and the cross-partial $W_{ms}$). This page states a first-order result and a labelled global case with linear Home demand and supply; the source's Proposition 1 for general demand and supply is [an agreement on subsidies alone cannot improve on noncooperation](contracting-on-subsidies-alone-cannot-help.md), which this page does not cover. (Read in the published version.)
