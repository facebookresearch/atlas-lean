# Neutralized strategic externalities give dominant-strategy implementation

In the environment of full implementation under belief restrictions, let $L_i : \Theta_{-i} \to \mathbb{R}$ be continuously differentiable and $f_i : \Theta_i \to \mathbb{R}$ continuous, for each agent $i$, and let $\mathcal B^\rho$ be the belief restrictions $B^\rho_{\theta_i} = \{b_i : \int L_i\,db_i = f_i(\theta_i)\}$, assumed nonempty. Suppose that for every agent $i$, profile $m$ and state $\theta$:

1. $m_i \mapsto W_i(m_i, m_{-i}; \theta) - f_i(m_i)$ is strictly decreasing; and
2. $\frac{\partial W_i}{\partial m_j}(m; \theta)$ $+ \frac{\partial L_i}{\partial m_j}(m_{-i}) = 0$ for every $j \neq i$.

Then the [moment-condition transfers](moment-conditions-and-moment-condition-transfers.md) $t^\rho$ implement $d$ in $\mathcal B^\rho$-dominant strategies, and they fully $\mathcal B$-implement $d$ for all belief restrictions $\mathcal B$ with $B_{\theta_i} \subseteq B^\rho_{\theta_i}$ for all $i$ and $\theta_i$.

## Proof sketch

Write $g(m; \theta) = W_i(m; \theta) + L_i(m_{-i}) - f_i(m_i)$ for the derivative of $U_i$ in $m_i$ under $t^\rho$. By condition 2, $g$ has zero partial derivatives in every $m_j$, $j \neq i$, so on the box $M_{-i}$ (integrating along coordinate segments) it does not depend on $m_{-i}$; evaluating at $m_{-i} = \theta_{-i}$ and using $W_i(\theta; \theta) = 0$ gives $g(\theta_i, m_{-i}; \theta) = L_i(\theta_{-i}) - f_i(\theta_i)$. Hence $U_i(m_i, m_{-i}; \theta) = U_i(\theta_i, m_{-i}; \theta)$ $+ \int_{\theta_i}^{m_i} g(s, \theta_{-i}; \theta)\,ds$, and for a conjecture $\mu \in C^{\mathcal B^\rho}_{\theta_i}$ the expected payoff of $m_i$ differs from that of $\theta_i$ by $\int\!\int_{\theta_i}^{m_i} g(s, \theta_{-i}; \theta)\,ds\,d\mu$, which does not depend on the opponents' reports. The function $G(s) = \int g(s, \theta_{-i}; \theta)\,d\mu$ is continuous by dominated convergence (all functions are continuous on compact sets), strictly decreasing by condition 1, and $G(\theta_i)$ $= \int L_i\,d\,\mathrm{marg}_{\Theta_{-i}}\mu - f_i(\theta_i) = 0$ because that marginal lies in $B^\rho_{\theta_i}$. So the expected payoff gain $\int_{\theta_i}^{m_i} G$ is negative for every $m_i \neq \theta_i$, and $\theta_i$ is the unique best reply to every conjecture: $R^{i,1}(\theta_i) = \{\theta_i\}$. If $B_{\theta_i} \subseteq B^\rho_{\theta_i}$, then $C^{\mathcal B}_{\theta_i} \subseteq C^{\mathcal B^\rho}_{\theta_i}$, so every $\mathcal B$-rationalizable report is $\mathcal B^\rho$-rationalizable, hence truthful, and the truth survives every round because it is the best reply to the truthful conjecture with any marginal in the nonempty set $B_{\theta_i}$.

## Depends on

- [Moment conditions and moment-condition transfers](moment-conditions-and-moment-condition-transfers.md)

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section III.B, Remark 2 and the discussion of trivial moment conditions; Appendix, proof of Proposition 3, Step 2.
