# Unique autarky equilibrium with two quality levels

In the [Fajgelbaum–Grossman–Helpman model](nested-logit-quality-model.md), let there be two quality levels, $Q = \{L, H\}$ with $0 < L < H$, and let firms price at the common mark-ups of the source, $p_q = c_q + \theta_q/q$. Write

$$\phi_q(y) = e^{(y - c_q)q - \theta_q}, \qquad x_q = \frac{f_qq}{\theta_q} \quad (q \in Q)$$

for the income effect on demand and the break-even sales of a variety of quality $q$, with $f_q > 0$ and $\theta_q \in (0, 1)$, and let $\mathbb E$ be the expectation over the income distribution $G$. An *autarky equilibrium with both segments active* is a pair $(n_L, n_H)$ with $n_L, n_H > 0$ solving the market-clearing conditions

$$x_q = N\,\mathbb E\Bigl[\frac{n_q^{\theta_q - 1}\phi_q(y)}{n_L^{\theta_L}\phi_L(y) + n_H^{\theta_H}\phi_H(y)}\Bigr] \qquad (q = L, H).$$

**Theorem.** There is exactly one autarky equilibrium with both segments active.

**Proof.** For $n_L, n_H > 0$ let

$$r_L(y) = n_L^{\theta_L}\phi_L(y)/\bigl(n_L^{\theta_L}\phi_L(y) + n_H^{\theta_H}\phi_H(y)\bigr) \in (0, 1)$$

and $r_H = 1 - r_L$. Multiplying the condition for $q$ by $n_q$, the system is equivalent to $n_Lx_L = N\mathbb E[r_L]$ and $n_Hx_H = N\mathbb E[r_H]$. Since $\mathbb E[r_L] + \mathbb E[r_H] = 1$, any solution has $n_Lx_L + n_Hx_H = N$, and on that line the second equation follows from the first. So the solutions are exactly the pairs $n_L = tN/x_L$, $n_H = (1 - t)N/x_H$ with $t \in (0, 1)$ and $h(t) = 0$, where $h(t) = \mathbb E[r_L(y; t)] - t$ and $r_L(y; t)$ is $r_L$ at these $n_L, n_H$.

*Derivative.* Writing $a = n_L^{\theta_L}$ and $b = n_H^{\theta_H}$, we have $d\ln a/dt = \theta_L/t$ and $d\ln b/dt = -\theta_H/(1 - t)$, and $\ln r_L = \ln a + \ln\phi_L - \ln(a\phi_L + b\phi_H)$, so

$$\frac{\partial r_L}{\partial t} = r_L\Bigl[(1 - r_L)\frac{d\ln a}{dt} - r_H\frac{d\ln b}{dt}\Bigr] = r_Lr_H\Bigl(\frac{\theta_L}{t} + \frac{\theta_H}{1 - t}\Bigr).$$

On any $[\alpha, \beta] \subset (0, 1)$ this derivative is continuous in $t$ and bounded by $\frac14(\theta_L/\alpha + \theta_H/(1 - \beta))$, uniformly in $y$, so $h$ is continuously differentiable on $(0, 1)$ with $h'(t) = (\theta_L/t + \theta_H/(1 - t))\,\mathbb E[r_Lr_H] - 1$ (differentiation under the expectation, by the mean value theorem and dominated convergence).

*Boundary behavior.* For $t \le 1/2$ we have $a \le (N/(2x_L))^{\theta_L}$ and $b \le (N/x_H)^{\theta_H}$, so

$$r_L(y; t)/t^{\theta_L} \ge g(y) := (N/x_L)^{\theta_L}\phi_L(y)/\bigl((N/(2x_L))^{\theta_L}\phi_L(y) + (N/x_H)^{\theta_H}\phi_H(y)\bigr) > 0,$$

and hence $\mathbb E[r_L]/t \ge t^{\theta_L - 1}\mathbb E[g]$ with $\mathbb E[g] > 0$. Since $\theta_L < 1$, the right side tends to $\infty$ as $t \to 0^+$, so $h(t) > 0$ for all small $t$. Symmetrically, for $t \ge 1/2$, $r_H(y; t)/(1 - t)^{\theta_H}$ is bounded below by a positive function of $y$, so $\mathbb E[r_H]/(1 - t) \to \infty$ as $t \to 1^-$ and $h(t) = (1 - t) - \mathbb E[r_H] < 0$ for all $t$ near $1$. By the intermediate value theorem $h$ has a zero in $(0, 1)$.

*Uniqueness.* At any zero $t$ of $h$, $\mathbb E[r_L] = t$ and, since $r_H = 1 - r_L$,

$$\mathbb E[r_Lr_H] = \mathbb E[r_L] - \mathbb E[r_L^2] \le \mathbb E[r_L] - \mathbb E[r_L]^2 = t(1 - t).$$

Hence $h'(t) \le \theta_L(1 - t) + \theta_Ht - 1 < 0$, because $\theta_L, \theta_H < 1$. Suppose $h$ had two zeros $t_1 < t_2$. Zeros of $h$ are isolated (each has $h' < 0$), so $[t_1, t_2]$ contains finitely many, and there are consecutive zeros $s_1 < s_2$ with no zero between them. Since $h'(s_1) < 0$, $h < 0$ just to the right of $s_1$; since $h'(s_2) < 0$, $h > 0$ just to the left of $s_2$; so $h$ has a zero strictly between them by the intermediate value theorem, a contradiction. Thus $h$ has exactly one zero, and the system has exactly one solution with $n_L, n_H > 0$.

## Depends on

- [Fajgelbaum–Grossman–Helpman model of income distribution and product quality](nested-logit-quality-model.md)

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Dominated convergence theorem](../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section II.B (the common mark-ups (6), demand (7) and profits (8)), Section III (break-even sales (9), aggregate demand (10), market clearing (11) and the argument that every segment is active) and Proposition 1, with its proof in Appendix A ((A1)–(A2), the curves LL and HH, and the determinant (A3), positive because $r_L$ and $r_H$ are negatively correlated and the $\theta_q$ are below one). The page gives the existence and uniqueness argument along the aggregate-demand line $n_Lx_L + n_Hx_H = N$, where the source's determinant bound becomes the variance bound above. Formulas read from rendered page images of the published (University of Chicago Press typeset, not JSTOR) copy. (Read in the published version.)
- Not stated here: the source's argument (Section III, p. 732, from demand (7)) that in an autarky equilibrium every quality segment is active. The theorem above is restricted to equilibria in which both segments are active, so it covers Proposition 1 only in part.
