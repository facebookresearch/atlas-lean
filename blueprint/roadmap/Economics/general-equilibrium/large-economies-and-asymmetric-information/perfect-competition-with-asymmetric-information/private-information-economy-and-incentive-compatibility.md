# Private information economy and incentive compatibility

In the setting of an [idiosyncratic signal process](idiosyncratic-signal-process.md), with agent space $(I, \mathcal I, \lambda)$, finite state set $S$, signal profiles $(T, \mathcal T)$ and probability $P$ on $S \times T$, let each agent $i$ have a utility $u(i, x, s) \ge 0$ for consumption bundles $x \in \mathbb{R}^m_+$ in state $s$, measurable in $i$ and continuous and strictly monotone in $x$ for each $s$, and an endowment $e(i) \in \mathbb{R}^m_+$, with $e$ integrable and $\int_I e\, d\lambda \in \mathbb{R}^m_{++}$. Write $P_T$ for the marginal of $P$ on $T$, $P_S(\cdot \mid t)$ for the conditional distribution of the state given the profile, and $P_{S \times T_{-i}}(\cdot \mid t_i)$ for the conditional distribution of the state and the other agents' signals given agent $i$'s signal.

- With profile $t$ announced, agent $i$'s *ex post utility* of $x$ is $U(i, x, t) = \sum_{s \in S} u(i, x, s)\, P_S(\{s\} \mid t)$, and $\mathcal E^p_t = \{(I, \mathcal I, \lambda), U(\cdot, \cdot, t), e\}$ is a large deterministic economy.
- An *allocation* of the private information economy is a map $x^p : I \times T \to \mathbb{R}^m_+$ that is integrable on $(I \times T, \mathcal I \boxtimes \mathcal T, \lambda \boxtimes P_T)$, where this page takes

    $$\lambda \boxtimes P_T(A) = \sum_{s \in S} P_S(\{s\})\, \lambda \boxtimes P^T_s(A):$$

    the measure the source's $\lambda \boxtimes P$ gives the sets $A \times S$, which extends $\lambda \otimes P_T$ because each $\lambda \boxtimes P^T_s$, a Fubini extension of $\lambda \otimes P^T_s$, extends that product measure and $P_T = \sum_s P_S(\{s\}) P^T_s$, so on measurable rectangles

    $$\lambda \boxtimes P_T(B \times C) = \sum_s P_S(\{s\})\, \lambda(B) P^T_s(C) = \lambda(B) P_T(C),$$

    and the two measures agree on $\mathcal I \otimes \mathcal T$ by uniqueness of the product measure; it is *ex post feasible*, *ex post efficient* or an *ex post Walrasian allocation* if, for $P_T$-almost every $t$, the allocation $x^p_t = x^p(\cdot, t)$ is feasible, efficient, or (with a measurable price function $p : T \to \Delta^m$, the price simplex) a competitive equilibrium allocation of $\mathcal E^p_t$ at prices $p_t$.

- For agent $i$ with signal $t_i$ who reports $t'_i$, let

    $$U_i(x^p_i, t'_i \mid t_i) = \int_{S \times T_{-i}} u\bigl(i, x^p_i(t_{-i}, t'_i), s\bigr)\, dP_{S \times T_{-i}}(\cdot \mid t_i).$$

    The allocation $x^p$ is *incentive compatible* if for $\lambda$-almost every $i$, $U_i(x^p_i, t_i \mid t_i) \ge U_i(x^p_i, t'_i \mid t_i)$ for almost all $t_i, t'_i \in T^0$ with respect to the distribution of agent $i$'s signal.

The formula above for $\lambda \boxtimes P_T$ is the one determined by the Section 2 construction of $\lambda \boxtimes P$.

## Depends on

- [Idiosyncratic signal process](idiosyncratic-signal-process.md)
- [Fubini extension](../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-fubini-extension.md)
- [Essential pairwise independence](../../../../Probability/laws-of-large-numbers/exact-law-of-large-numbers-on-fubini-extensions/is-ess-pairwise-indep.md)

## Proof depends on

No further page. The claim that $\lambda \boxtimes P_T$ extends $\lambda \otimes P_T$ uses the Fubini-extension page listed under Depends on, for the fact that each $\lambda \boxtimes P^T_s$ extends $\lambda \otimes P^T_s$, and the uniqueness of a finite measure on $\mathcal I \otimes \mathcal T$ given its values on measurable rectangles.

## Sources

- Y. Sun and N. C. Yannelis, "Perfect competition in asymmetric information economies: compatibility of efficiency and incentives", *Journal of Economic Theory* 134:175–194, 2007, <https://doi.org/10.1016/j.jet.2006.03.001>: Section 2 (agents, states, signals and the conditional Fubini extensions), Section 3.1 (Definitions 2 and 3) and Section 3.2 (Definition 4).
