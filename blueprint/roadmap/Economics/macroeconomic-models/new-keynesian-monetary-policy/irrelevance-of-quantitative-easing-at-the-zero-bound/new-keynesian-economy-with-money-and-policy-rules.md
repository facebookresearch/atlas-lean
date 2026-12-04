# New Keynesian economy with money and policy rules

A representative household maximizes

$$\mathbb{E}_t\sum_{T\ge t}\beta^{T-t}\{u(C_T, M_T/P_T; \xi_T) - \int_0^1 \upsilon(H_T(j); \xi_T)dj\},$$

where $C$ is a Dixit–Stiglitz
aggregate with elasticity $\theta > 1$, $P$ the corresponding price index, $M$ end-of-period base money and $H(j)$ labour of type $j$; $u$ is
concave, increasing in consumption, and increasing in real balances up to a satiation level $\bar m(C; \xi)$ beyond which it is constant,
and $\upsilon$ is increasing and convex. Markets are complete. Writing $L(Y, i; \xi)$ for real money demand (with $L(Y, 0; \xi) = \bar m(Y; \xi)$),
household optimality is the Euler equation

$$u_c(Y_t, M_t/P_t; \xi_t) = \beta\mathbb{E}_t[u_c(Y_{t+1}, M_{t+1}/P_{t+1}; \xi_{t+1})(1 + i_t)P_t/P_{t+1}],$$

the
conditions $M_t/P_t \ge L(Y_t, i_t; \xi_t)$ and $i_t \ge 0$ with complementary slackness, a finiteness bound and a transversality condition on
total government liabilities $D_t$. Goods $y_t(i) = A_tf(h_t(i))$ are produced by monopolistic competitors; a fraction $\alpha \in (0, 1)$ of industries
keeps its price each period, revising industries choose $p^*_t$ by the Calvo first-order condition, and

$$P_t = [(1-\alpha)p_t^{*1-\theta} + \alpha P_{t-1}^{1-\theta}]^{1/(1-\theta)} .$$

Assets pay state-contingent money, goods and securities and are priced by

$$Q_{t,T} = \beta^{T-t}u_c(C_T, M_T/P_T; \xi_T)/u_c(C_t, M_t/P_t; \xi_t) .$$

Policy is given by: an interest-rate rule $i_t = \phi(P_t/P_{t-1}, Y_t; \tilde\xi_t) \ge 0$; a base-supply rule

$$M_t = P_tL[Y_t, \phi(\cdot); \xi_t]\,\psi(P_t/P_{t-1}, Y_t; \tilde\xi_t)$$

with $\psi = 1$ whenever $\phi > 0$ and $\psi \ge 1$ otherwise; a central-bank portfolio rule
$\omega^m_t = \omega^m(P_t/P_{t-1}, Y_t; \tilde\xi_t)$; a liabilities rule $D_t/P_t = d(D_{t-1}/P_{t-1}, P_t/P_{t-1}, Y_t; \tilde\xi_t)$ with taxes implied by the flow
government budget constraint; and a debt-composition rule $\omega^f_t = \omega^f(P_t/P_{t-1}, Y_t; \tilde\xi_t)$, the share vectors summing to one. A
*rational-expectations equilibrium* is a collection of processes

$$\{p^*_t, P_t, Y_t, i_t, \mathbf q_t, M_t, \omega^m_t, D_t, \omega^f_t\} ,$$

functions of the history of
disturbances, satisfying the demand conditions, the supply conditions, the no-arbitrage asset prices and these policy rules.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. B. Eggertsson and M. Woodford, "The zero bound on interest rates and optimal monetary policy", *Brookings Papers on Economic Activity* 2003(1):139–233, <https://doi.org/10.1353/eca.2003.0010>, equations (1)–(17) and the definition of rational-expectations equilibrium (printed pp.148–156).
