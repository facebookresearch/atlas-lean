# Moment conditions that limit strategic externalities give full implementation

In the environment of full implementation under belief restrictions, an allocation rule $d$ is fully $\mathcal B$-implementable if there is a [$\mathcal B$-consistent moment condition](moment-conditions-and-moment-condition-transfers.md) $\rho = (L_i, f_i)_{i \in I} \in \varrho(\mathcal B)$ such that, for all $i$, $\theta_i$, $m_i$, $m_i'$ and all $\mu \in C^{\mathcal B^\rho}_{\theta_i}$:

(1)

$$
\int \frac{\partial W_i}{\partial m_i}(m_i, m_{-i}; \theta_i, \theta_{-i})\,d\mu < f_i'(m_i)
$$

; and

(2)

$$
\int \big|\frac{\partial W_i}{\partial m_i}(m_i', m_{-i}; \theta) - f_i'(m_i')\big|\,d\mu > \sum_{j \neq i}\int \big|\frac{\partial W_i}{\partial m_j}(m_i, m_{-i}; \theta) + \frac{\partial L_i}{\partial m_j}(m_{-i})\big|\,d\mu
$$

.

Moreover, for such $\rho$ the moment-condition transfers $t^\rho$ fully $\mathcal B^\rho$-implement $d$, hence fully $\mathcal B$-implement it. Both conditions hold if, for all $i$, $\theta$, $m_{-i}$, $m_i$ and $m_i'$, $\frac{\partial W_i}{\partial m_i}(m; \theta) < f_i'(m_i)$ and

$$
\big|\frac{\partial W_i}{\partial m_i}(m_i', m_{-i}; \theta) - f_i'(m_i')\big| > \sum_{j \neq i}\big|\frac{\partial W_i}{\partial m_j}(m; \theta) + \frac{\partial L_i}{\partial m_j}(m_{-i})\big|
$$

(Remark 2).

## Depends on

- [Moment conditions and moment-condition transfers](moment-conditions-and-moment-condition-transfers.md)

## Proof depends on

- [Segment-bounded strategic externalities give full implementation](../belief-free-full-implementation-by-transfers/segment-bounded-strategic-externalities-give-full-implementation.md)

## Expansion

Under $t^\rho$ the report $m_i = \theta_i$ satisfies the first-order condition for every conjecture in $C^{\mathcal B^\rho}_{\theta_i}$ concentrated on truthful opponents, and condition 1 makes the expected payoff strictly concave, so the mechanism is strictly $\mathcal B^\rho$-incentive compatible; the source then concludes by its limited-strategic-externalities theorem, with condition 2 as that theorem's condition for the payoffs $U_i$ under $t^\rho$, whose cross derivatives are $\partial W_i/\partial m_j + \partial L_i/\partial m_j$. The limited-externalities theorem on this site, [segment-bounded strategic externalities give full implementation](../belief-free-full-implementation-by-transfers/segment-bounded-strategic-externalities-give-full-implementation.md), averages the cross effects along the segment from the opponents' types to their reports and assumes the regularity of rationalizability (its condition 3). A good expansion either shows that condition 2 implies that segment-averaged condition for these payoffs (it does, for instance, under the pointwise conditions of Remark 2 when $\partial W_i/\partial m_j + \partial L_i/\partial m_j$ does not depend on $m_{-i}$), or states and proves the limited-externalities theorem in the form that condition 2 provides, and links the result.

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section III.B, Theorem 2, the transfers (10), Remark 2 and the discussion after them (pp. 2256–2258); Appendix, proof of Theorem 2.
