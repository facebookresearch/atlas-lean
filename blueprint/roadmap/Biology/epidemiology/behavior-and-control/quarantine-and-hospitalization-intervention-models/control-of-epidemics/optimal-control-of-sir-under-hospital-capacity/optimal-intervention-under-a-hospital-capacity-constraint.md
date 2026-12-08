# Optimal intervention for an SIR epidemic under a hospital capacity constraint

Consider the normalized SIR model with a time-dependent reduction of the contact rate,

$$
x' = -\gamma\,\sigma(t)\,x\,y, \qquad y' = \gamma\,\sigma(t)\,x\,y - \gamma\,y, \qquad t \in [0,T],
$$

where $x, y$ are the susceptible and infected fractions, $\gamma > 0$ the recovery rate and $\sigma(t) \in [\sigma_s, \sigma_f]$ the controlled basic reproduction number, with $0 \le \sigma_s < \sigma_f$ and $\sigma_s < 1$ (strict intervention $\sigma_s$, no intervention $\sigma_f$). The intervention budget is the integral constraint $\int_0^T \sigma(t)\,dt \ge \sigma_s \tau + \sigma_f (T - \tau)$, i.e. at most a total time $\tau$ of strict measures, with $0 \le \tau < T$, and the hospital constraint is $y(t) \le K$ for all $t$. The objective maximizes $x_\infty(x(T), y(T), \sigma_f)$, the limiting susceptible fraction when the epidemic runs free after $T$, i.e. it minimizes the final epidemic size. The initial state satisfies $x(0) = x_0 > 0$, $y(0) = y_0 > 0$, $x_0 + y_0 \le 1$, and, as in the source's Section III, the state constraint is inactive at the endpoints: $y_0 < K$ and the constrained optimal trajectory has $y^*(T) < K$ (used for normality in Lemma III.5).

**Theorem.** Let $\sigma^0$ be the (unique) optimal control without the hospital constraint and $(x^0, y^0)$ its trajectory. If $y^0(t) > K$ for some $t$, assume that every contact or exit point $s$ of the constrained extremal satisfies $x^*(s) > 1/\sigma_f$. Then the optimal control of the constrained problem is unique and has the form

$$
\sigma^*(t) = \begin{cases} \sigma_f, & 0 \le t \le t_1^*, \\ 1/x^*(t), & t_1^* < t \le t_2^*, \\ \sigma_s, & t_2^* < t \le t_2^* + \mu^*, \\ \sigma_f, & t_2^* + \mu^* < t \le T. \end{cases}
$$

If $y^0 \le K$ throughout, then $t_1^* = t_2^*$ and $\sigma^* = \sigma^0$ (no intervention, then one strict-intervention interval, then no intervention). Otherwise $t_1^* = t_b$, the time at which the uncontrolled trajectory ($\sigma \equiv \sigma_f$) first reaches $y = K$, and $(t_2^*, \mu^*)$ are given by the source's Theorem IV.1 as follows. For $t_2 \ge t_1^*$ let

$$F(t_2) = \tau + \frac{\sigma_f(t_2 - t_1^*)}{\sigma_s - \sigma_f} + \frac{1}{\gamma K(\sigma_s - \sigma_f)}\ln\Big(1 - \frac{\gamma K(t_2 - t_1^*)}{x(t_1^*)}\Big)$$

(the largest strict-intervention length that the budget allows after a boundary arc on $[t_1^*, t_2]$), let $t_m = \min\{T,\ t_1^* + (x(t_1^*) - 1/\sigma_f)/(\gamma K)\}$ and $t_f = \max\{t \in [t_1^*, t_m] : F(t) \ge 0\}$, let $t_c \in [t_1^*, t_f]$ be the point where the increasing function $t_2 + F(t_2)$ crosses $T$ (with $t_c = t_1^*$ if $t_2 + F(t_2) > T$ on $(t_1^*, t_f]$ and $t_c = t_f$ if $t_2 + F(t_2) < T$ on $[t_1^*, t_f)$), let $G(t_2) = \min\{F(t_2), T - t_2\}$, and let

$$w_b(t_2) = \int_{t_2}^{t_2 + G(t_2)} \frac{\sigma_f x(r) - 1}{y(r)}\,dr$$

along the trajectory of the control with switching times $t_1^*$, $t_2$, $t_2 + G(t_2)$. Then $\mu^* = G(t_2^*)$, and: if $w_b(t_c) \le 0$, $t_2^*$ is the unique zero of $w_b$ in $(t_1^*, t_c]$ (Case 2.1; the source's Theorem IV.1 prints the open interval, but its proof gives $(t_1^*, t_c]$, and $w_b(t_c) = 0$ yields $t_2^* = t_c$); if $0 < w_b(t_c) \le 1/(\gamma K)$, then $t_2^* = t_c$ (Case 2.2); if $w_b(t_c) > 1/(\gamma K)$, $t_2^*$ is the unique $t \in (t_c, t_f)$ with $w_b(t) = 1/(\gamma K)$ (Case 2.3).

## Expansion

On the boundary arc the control $\sigma = 1/x$ makes $y' = \gamma y(\sigma x - 1) = 0$, holding the number of infected exactly at hospital capacity; it is admissible as long as $1/x \in [\sigma_s, \sigma_f]$, which the contact-point condition $x > 1/\sigma_f$ guarantees. Necessary conditions for state-constrained problems (Pontryagin with a measure multiplier) restrict optimal controls to bang–boundary–bang concatenations, and comparison of the remaining finitely many candidates gives uniqueness. The structure says: let the epidemic grow freely until hospitals fill, keep them exactly full, then spend the remaining strict-intervention budget in one block.

## Sources

- Rocío Balderrama, Mariana Inés Prieto, Constanza Sánchez de la Vega and Federico Vazquez, *Optimal control for a SIR model with limited hospitalised patients*, arXiv:2406.06770, Theorem 2.1 (Section 2) and Theorem 4.1 (Section 4). <https://doi.org/10.48550/arXiv.2406.06770> Published version: Mathematical Biosciences 378 (2024) 109317, <https://doi.org/10.1016/j.mbs.2024.109317>.
