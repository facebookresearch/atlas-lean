# Segment-bounded strategic externalities give full implementation

In the environment of full implementation under belief restrictions, fix belief restrictions $\mathcal B$ and a direct mechanism $(d, t)$ with twice continuously differentiable transfers, so that each $U_i(m; \theta) = v_i(d(m), \theta) + t_i(m)$ is twice continuously differentiable in $m$ with partial derivatives continuous in $(m, \theta)$. Each $\Theta_i = M_i$ is a compact interval, so $M = \Theta$ is a compact box and, for $m_{-i}, \theta_{-i} \in M_{-i}$, every point $\theta_{-i} + s(m_{-i} - \theta_{-i})$ with $s \in [0,1]$ lies in $M_{-i}$. For $j \neq i$ let

$$S_{ij}(m_i, m_{-i}, \theta) = \int_0^1 \Big| \frac{\partial^2 U_i}{\partial m_i\, \partial m_j}\big(m_i,\, \theta_{-i} + s(m_{-i} - \theta_{-i});\, \theta\big) \Big|\, ds,$$

the average size of the cross effect of $j$'s report on $i$'s marginal payoff along the segment from the opponents' types to their reports. Suppose:

1. $(d, t)$ is strictly $\mathcal B$-incentive compatible;
2. for every $i$, $\theta_i$ and $\mu \in C^{\mathcal B}_{\theta_i}$, the expected payoff $m_i \mapsto \int U_i(m_i, m_{-i}; \theta)\, d\mu$ is strictly concave on $M_i$;
3. (regularity of rationalizability) for every $i$ the set $R_i$ of pairs $(\theta_i, m_i)$ with $m_i$ $\mathcal B$-rationalizable for $\theta_i$ is closed in $\Theta_i \times M_i$, and every such $m_i$ is a best reply of $\theta_i$ to some $\mu \in C^{\mathcal B}_{\theta_i}$ concentrated on the set $R_{-i}$ of $(\theta_{-i}, m_{-i})$ with $(\theta_j, m_j) \in R_j$ for all $j \neq i$;
4. (segment-bounded limited strategic externalities) for every $i$, $\theta_i$, $\mu \in C^{\mathcal B}_{\theta_i}$ and $m_i, m_i' \in M_i$,

$$\Big| \int \frac{\partial^2 U_i}{\partial m_i^2}(m_i', m_{-i}; \theta)\, d\mu \Big| > \int \sum_{j \neq i} S_{ij}(m_i, m_{-i}, \theta)\, d\mu.$$

Then truthful reporting is the only $\mathcal B$-rationalizable report of every type, so $t$ fully $\mathcal B$-implements $d$. This is a conditional theorem: condition 3 is assumed, not derived. When the cross effects do not depend on the opponents' reports, $S_{ij}$ is the cross effect itself and condition 4 is the limited-strategic-externalities condition (7) of the source; in general the two conditions evaluate the cross effects at different reports, and the source states its conclusion under (7), with conditions 1–3 (the last as a standing property of its mechanisms).

## Proof sketch

*Integrability.* The function

$$
h(s, m, \theta) = |\partial^2 U_i/\partial m_i \partial m_j(m_i, \theta_{-i} + s(m_{-i} - \theta_{-i}); \theta)|
$$

is continuous on the compact set $[0,1] \times M \times \Theta$, so by the extreme value theorem it is bounded by some $K$. If $(m^{(n)}, \theta^{(n)}) \to (m, \theta)$, then $h(s, m^{(n)}, \theta^{(n)}) \to h(s, m, \theta)$ for every $s$, with the constant bound $K$, so dominated convergence gives $S_{ij}(m^{(n)}, \theta^{(n)}) \to S_{ij}(m, \theta)$. Thus each $S_{ij}$ is continuous and bounded by $K$, hence Borel measurable and integrable for every probability measure; the own term $\partial^2 U_i/\partial m_i^2$ is continuous on a compact set, hence bounded and integrable in the same way.

*Expected marginal payoffs.* For a conjecture $\nu$ put $F_\nu(x)$ $= \int \frac{\partial U_i}{\partial m_i}(x, m_{-i}; \theta)\, d\nu$. The difference quotients of the integrand are bounded by $\max |\partial^2 U_i/\partial m_i^2|$ (mean value theorem) and converge pointwise, so dominated convergence along $h \to 0$ makes $F_\nu$ differentiable with continuous derivative

$$
F_\nu'(x) = \int \frac{\partial^2 U_i}{\partial m_i^2}(x, m_{-i}; \theta)\, d\nu
$$

; in the same way $F_\nu$ is the derivative of the expected payoff. Under condition 2, $F_\nu$ is nonincreasing, so $F_\nu' \le 0$.

*Contradiction.* By condition 3 the largest distance $l = \max_i \max_{(\theta_i, m_i) \in R_i} |m_i - \theta_i|$ exists. Suppose $l > 0$, attained at $i$ and $(\theta_i^*, m_i^*)$ with, say, $m_i^* > \theta_i^*$ (the other case is symmetric). By condition 3, $m_i^*$ is a best reply of $\theta_i^*$ to some $\mu \in C^{\mathcal B}_{\theta_i^*}$ concentrated on $R_{-i}$. Let $\mu^*$ have the same marginal on $\Theta_{-i}$ and put all its mass on truthful reports, $m_{-i} = \theta_{-i}$; then $\mu^* \in C^{\mathcal B}_{\theta_i^*}$, and by condition 1, $\theta_i^*$ is the best reply to $\mu^*$. A maximizer above the lowest report has nonnegative left difference quotients, and one below the highest report has nonpositive right ones, so $F_\mu(m_i^*) \ge 0 \ge F_{\mu^*}(\theta_i^*)$, that is,

$$A := F_\mu(\theta_i^*) - F_\mu(m_i^*) \;\le\; F_\mu(\theta_i^*) - F_{\mu^*}(\theta_i^*) =: B.$$

By the mean value theorem, $A = -F_\mu'(m_i')\,(m_i^* - \theta_i^*) = |F_\mu'(m_i')|\, l$ for some $m_i' \in (\theta_i^*, m_i^*)$. The integrand of $F_{\mu^*}(\theta_i^*)$ depends only on $\theta_{-i}$, and $\mu$ and $\mu^*$ have the same marginal there, so $B = \int [g(m_{-i}) - g(\theta_{-i})]\, d\mu$ with $g(y) = \frac{\partial U_i}{\partial m_i}(\theta_i^*, y; \theta)$. Along $\gamma(s) = \theta_{-i} + s(m_{-i} - \theta_{-i})$, the chain rule makes $s \mapsto g(\gamma(s))$ continuously differentiable with derivative

$$
\sum_{j \neq i} \frac{\partial^2 U_i}{\partial m_i \partial m_j}(\theta_i^*, \gamma(s); \theta)(m_j - \theta_j)
$$

, so the fundamental theorem of calculus gives

$$|g(m_{-i}) - g(\theta_{-i})| = \Big| \int_0^1 \sum_{j \neq i} \frac{\partial^2 U_i}{\partial m_i \partial m_j}(\theta_i^*, \gamma(s); \theta)(m_j - \theta_j)\, ds \Big| \le \sum_{j \neq i} S_{ij}(\theta_i^*, m_{-i}, \theta)\, |m_j - \theta_j|,$$

with no choice of an intermediate point (the integrand is bounded and measurable in $s$ by the integrability step). On $R_{-i}$, where $\mu$ is concentrated, $|m_j - \theta_j| \le l$, so $B$ $\le l \int \sum_{j \neq i} S_{ij}(\theta_i^*, m_{-i}, \theta)\, d\mu$. Hence $|F_\mu'(m_i')|$ $\le \int \sum_{j \neq i} S_{ij}(\theta_i^*, m_{-i}, \theta)\, d\mu$, contradicting condition 4 for $(m_i, m_i') = (\theta_i^*, m_i')$. So $l = 0$. Finally truthful reports survive every round of deletion, by condition 1 and induction (truth is the best reply to the truthful conjectures in $C^{\mathcal B}_{\theta_i}$), so each $R_i(\theta_i) = \{\theta_i\}$.

## Depends on

- [Full implementation under belief restrictions](full-implementation-under-belief-restrictions.md)

## Proof depends on

- [Extreme value theorem](../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Chain rule for Jacobian matrices](../../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md)
- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section I (compact type and report intervals $\Theta_i = M_i$, smoothness of $v_i$, $d$ and $t$), Section II (Definitions 2–4, Theorem 1 and condition (7)) and the Appendix proof of Theorem 1, whose argument this follows with the cross effects integrated along the whole segment.
