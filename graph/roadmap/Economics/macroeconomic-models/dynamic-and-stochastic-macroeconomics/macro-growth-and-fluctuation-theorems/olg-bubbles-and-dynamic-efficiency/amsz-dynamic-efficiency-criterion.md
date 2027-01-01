# Abel-Mankiw-Summers-Zeckhauser efficiency criterion

Abel, Mankiw, Summers and Zeckhauser give a test of dynamic efficiency for stochastic economies with production: if the capital sector pays out more than it absorbs by a uniform margin in every period and state, the equilibrium is efficient; if it always absorbs more, it is not. The test needs output to be bounded in terms of capital.

**Setting.** A stochastic overlapping-generations economy with production has a single good, and every generation lives for the same finite number of periods and has monotone preferences. Output is $Y_t=F_t(K_t,L_t)$, where $F_t$ depends on the state, has constant returns and is concave and of class $C^2$ in $K$; labor $L_t$ is given, and $K_{t+1}=(1-d)K_t+I_t$ with $d\in[0,1]$. Markets are complete, with strictly positive state prices $\pi_t$. Let $D_t=\Pi_t-I_t$ be the net cash flow from the capital sector to households, where $\Pi_t=K_t\,\partial_KF_t(K_t,L_t)$ is gross capital income (output minus wages) and $I_t$ gross investment. Let $V_t>0$ be the value of the capital stock at the end of date $t$, after $D_t$ has been paid; here $V_t=K_{t+1}$. For some $M<\infty$ consider the conditions, at all dates and states,

$$
\text{(A)}\quad Y_t\le M\,V_t,\qquad\qquad\text{(B)}\quad -K_t^2\,\partial_K^2F_t(K,L_t)\le M\,V_t\quad\text{for }\tfrac12K_t\le K\le K_t .
$$

**Theorem (after Abel, Mankiw, Summers and Zeckhauser 1989).** Let an equilibrium of this economy be given.

1. If (A) holds and there is $\varepsilon>0$ with $D_t/V_t\ge\varepsilon$ at every date and state, the equilibrium is dynamically efficient: no feasible reallocation makes every generation weakly and some strictly better off.
2. If (B) holds and there is $\varepsilon>0$ with $D_t/V_t\le-\varepsilon$ at every date and state, the equilibrium is dynamically inefficient.

**Remark.** Without (A) the first part fails. Let each generation have one worker, $d=1$, $Y_t=\tfrac12K_t+(1+2K_{t+1})L_t$ with $K_t=4^{-t}$ (the second coefficient is an exogenous sequence), and utility $\ln(1+c^y)+\ln(1+c^o)$. Workers save $K_{t+1}$, consume $1+K_{t+1}$ when young and $\tfrac12K_{t+1}$ when old, and the gross interest rate is $\tfrac12$. Here $D_t/V_t=1$. But if every young worker gives $\tfrac1{10}$ to an old one at every date, everybody gains. The value of labor income is infinite.

## Expansion

- For 1: capital is priced by $\pi_tV_t=\mathbb{E}_t[\pi_{t+1}(D_{t+1}+V_{t+1})]$, so $\mathbb{E}[\pi_tV_t]\le(1+\varepsilon)^{-t}\pi_0V_0$. By (A) the value $\sum_t\mathbb{E}[\pi_tY_t]$ of aggregate resources is finite.
- A Pareto improvement would cost more than the equilibrium allocation at the prices $\pi$. But by concavity of $F_t$ and the pricing of capital, the net output $Y'_t-I'_t$ of another feasible capital path is worth at most $\lim_T\mathbb{E}[\pi_TV_T]=0$ more than that of the equilibrium. This rules out improving chains of transfers.
- For 2: lower the investment of date $0$ by $sK_1$ and scale all later capital stocks and investments by $1-s$. At a date $t\ge1$ this saves $sI_t$ and, by Taylor's formula and (B), costs at most $s\Pi_t+\frac{s^2}2MV_t$ of output. The gain is at least $(s\varepsilon-\frac{s^2}2M)V_t>0$ for $0<s<\min(\frac12,\frac{2\varepsilon}M)$. So consumption can be raised at every date and state.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Abel, Mankiw, Summers and Zeckhauser (1989), Assessing Dynamic Efficiency: Theory and Evidence, Review of Economic Studies 56(1), 1-19](https://doi.org/10.2307/2297746)
