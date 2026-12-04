# Approximate moment conditions give approximately truthful implementation

In the environment of full implementation under belief restrictions, let $\rho = (L_i, f_i)_{i \in I}$ satisfy conditions 1 and 2 of [the moment-condition theorem](moment-conditions-that-limit-strategic-externalities-give-full-implementation.md) but hold only approximately in $\mathcal B$: $\rho \in \varrho(\mathcal B, \varepsilon)$ for some $\varepsilon > 0$, that is, $\int L_i\,db_i$ $\in [f_i(\theta_i) - \varepsilon, f_i(\theta_i) + \varepsilon]$ for all $i$, $\theta_i$ and $b_i \in B_{\theta_i}$. For each $\theta_i$ define the smallest own concavity and the strongest strategic externality,

$$OC^\rho_i(\theta_i) = \min_{(m_i', \mu)}\int\Big|\frac{\partial W_i}{\partial m_i}(m_i', m_{-i}; \theta) - f_i'(m_i')\Big|\,d\mu, \qquad SE^\rho_i(\theta_i) = \max_{(m_i', \mu)}\sum_{j \neq i}\int\Big|\frac{\partial W_i}{\partial m_j}(m_i', m_{-i}; \theta) + \frac{\partial L_i}{\partial m_j}(m_{-i})\Big|\,d\mu,$$

over $m_i' \in M_i$ and $\mu \in C^{\mathcal B^\rho}_{\theta_i}$, and put $OC^\rho = \min_{i,\theta_i} OC^\rho_i(\theta_i)$ and $NSE^\rho = \max_{i,\theta_i} SE^\rho_i(\theta_i)/OC^\rho_i(\theta_i)$, so that $OC^\rho > 0$ and $NSE^\rho \in [0, 1)$. Then the transfers $t^\rho$ achieve approximately truthful $\mathcal B$-implementation: every $\mathcal B$-rationalizable report of type $\theta_i$ lies in

$$
\big[\theta_i - \frac{\varepsilon}{(1 - NSE^\rho)\,OC^\rho},\ \theta_i + \frac{\varepsilon}{(1 - NSE^\rho)\,OC^\rho}\big]
$$

. For $\varepsilon = 0$ this is the truthful implementation of the moment-condition theorem (Corollary 2).

## Depends on

- [Moment conditions that limit strategic externalities give full implementation](moment-conditions-that-limit-strategic-externalities-give-full-implementation.md)
- [Moment conditions and moment-condition transfers](moment-conditions-and-moment-condition-transfers.md)

## Proof depends on

- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)

## Expansion

The source bounds, round by round, the distance between a rationalizable report and the truth. At the truth, the first-order derivative of the expected payoff against a conjecture is at most $\varepsilon$ plus the cross effects times the opponents' misreports; concavity and the mean value theorem turn this into a bound on the own misreport divided by the own concavity, and iterating the bound over rounds of deletion converges to $\varepsilon/((1 - NSE^\rho)OC^\rho)$. The cross effects in that argument are evaluated between the opponents' types and reports, while $SE^\rho_i$ evaluates them at reported profiles. A good expansion either proves the bound with $SE^\rho_i$ replaced by its segment-averaged analogue, as in [segment-bounded strategic externalities give full implementation](../belief-free-full-implementation-by-transfers/segment-bounded-strategic-externalities-give-full-implementation.md), or shows that the two evaluations agree under the theorem's hypotheses (they do when $\partial W_i/\partial m_j + \partial L_i/\partial m_j$ does not depend on $m_{-i}$), and records that the bound for each round needs no regularity of rationalizability, since every rationalizable report survives every round.

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section IV.B, the definitions of $OC^\rho$ and $NSE^\rho$, Theorem 3 and Corollary 2 (pp. 2263–2264); Appendix, proof of Theorem 3.
