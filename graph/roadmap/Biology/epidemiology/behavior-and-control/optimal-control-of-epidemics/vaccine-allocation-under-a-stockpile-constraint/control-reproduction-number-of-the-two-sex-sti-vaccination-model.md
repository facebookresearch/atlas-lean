# Control reproduction number of the two-sex STI vaccination model

**Model.** In a heterosexual population of constant size, females ($k = f$) and males ($k = m$) are split into unvaccinated susceptible $S_k$, vaccinated susceptible $V_k$ and infectious $I_k$, with population sizes $N_k^* > 0$. With recruitment equal to exit rate $d_k > 0$, vaccination rate $u_k \ge 0$, vaccine effectiveness $\epsilon_k \in [0, 1]$ (vaccinated individuals have susceptibility $1 - \epsilon_k$), waning rate $\theta_k \ge 0$, recovery rate $\alpha_k \ge 0$ without immunity, transmission rates $\beta_{f\to m}, \beta_{m\to f} \ge 0$, and sex-specific forces of infection

$$\lambda_{m\to f} = \frac{\beta_{m\to f} I_m}{N_m^*}, \qquad \lambda_{f\to m} = \frac{\beta_{f\to m} I_f}{N_f^*},$$

the dynamics are, for $(k, j) \in \{(f, m), (m, f)\}$,

$$\dot S_k = d_k N_k^* - (\lambda_{j\to k} + u_k + d_k) S_k + \alpha_k I_k + \theta_k V_k, \qquad \dot V_k = u_k S_k - (1-\epsilon_k)\lambda_{j\to k} V_k - (d_k + \theta_k) V_k,$$

$$\dot I_k = \lambda_{j\to k}\bigl(S_k + (1 - \epsilon_k) V_k\bigr) - (\alpha_k + d_k) I_k .$$

The feasible region is the set of nonnegative states with $S_k + V_k + I_k = N_k^*$ for both sexes. The disease-free equilibrium $E_0$ has $I_f = I_m = 0$, $S_k = s_k^0 N_k^*$ and $V_k = v_k^0 N_k^*$, with

$$s_k^0 = \frac{d_k + \theta_k}{u_k + d_k + \theta_k}, \qquad v_k^0 = \frac{u_k}{u_k + d_k + \theta_k},$$

and the control reproduction number is

$$\mathcal R_c(u_f, u_m) = \sqrt{\frac{\beta_{f\to m}\bigl(s_m^0 + (1-\epsilon_m) v_m^0\bigr)}{\alpha_f + d_f} \cdot \frac{\beta_{m\to f}\bigl(s_f^0 + (1-\epsilon_f) v_f^0\bigr)}{\alpha_m + d_m}} .$$

**Theorem (threshold dynamics of the disease-free equilibrium).** Distances between states are measured in the maximum norm on $\mathbb{R}^6$.

1. If $\mathcal R_c(u_f, u_m) < 1$, then $E_0$ is locally exponentially stable: there are $\delta, C, \mu > 0$ such that every initial state $x_0$ with $\|x_0 - E_0\| < \delta$ has a solution on $[0, \infty)$ starting at $x_0$, and every such solution satisfies $\|x(t) - E_0\| \le C e^{-\mu t}\|x_0 - E_0\|$ for every $t \ge 0$.
2. If $\mathcal R_c(u_f, u_m) > 1$, then $E_0$ is unstable: there is $\varepsilon > 0$ such that, for every $\delta > 0$, some solution on an interval $[0, T]$ starts in the feasible region within distance $\delta$ of $E_0$ and satisfies $\|x(T) - E_0\| \ge \varepsilon$.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- $E_0$ is an equilibrium, and the only one with $I_f = I_m = 0$ ([the disease-free equilibrium](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/field-dfe-2.md), [its uniqueness](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/eq-dfe-of-field-eq-zero.md)); for $\mathcal R_c < 1$ it is locally asymptotically stable ([local asymptotic stability](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/dfe-locally-asymptotically-stable.md)).
- The next-generation matrix is anti-diagonal ([the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/next-generation-matrix-eq.md)) and its spectral radius is $\mathcal R_c(u_f, u_m)$ ([this identity](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0-eq-control-reproduction-number.md)); without vaccination $\mathcal R_0 = \mathcal R_c(0, 0) = \sqrt{\beta_{f\to m}\beta_{m\to f}/((\alpha_f + d_f)(\alpha_m + d_m))}$ ([the basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/basic-reproduction-number-eq.md)), and $\mathcal R_c(u_f, u_m) < \mathcal R_0$ whenever $u_f, u_m > 0$, $\epsilon_f, \epsilon_m > 0$ and $\beta_{f\to m}, \beta_{m\to f} > 0$ ([vaccination lowers the reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/control-reproduction-number-lt-basic-rep.md)).
- The effective susceptible fraction is $s_k^0 + (1-\epsilon_k)v_k^0 = 1 - \epsilon_k v_k^0$ ([this identity](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/effective-fraction-eq.md)), so vaccinating one sex alone multiplies $\mathcal R_0^2$ by $1 - \epsilon_k v_k^0$ ([females only](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/sq-control-reproduction-number-females.md), [males only](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/sq-control-reproduction-number-males.md)), and for $\epsilon_k > 0$ a one-sex coverage $v_k^0 > (1 - \mathcal R_0^{-2})/\epsilon_k$ pushes $\mathcal R_c$ below $1$ ([female-only coverage threshold](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/control-reproduction-number-lt-one-of-fe.md), [male-only coverage threshold](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/control-reproduction-number-lt-one-of-ma.md)).

The source states $R_0 > R_c(u_f, u_m)$ for $u_f, u_m > 0$ (Eq. (6)), for parameters that are all non-negative (Section 2); this fails, see the Expansion.

## Expansion

Only the two infectious classes are infected compartments. New infections of females come only from infectious males and vice versa, so the next-generation matrix is anti-diagonal,

$$K = \begin{pmatrix} 0 & \dfrac{\beta_{m\to f}\bigl(s_f^0 + (1-\epsilon_f)v_f^0\bigr)}{\alpha_m + d_m}\dfrac{N_f^*}{N_m^*} \\[2mm] \dfrac{\beta_{f\to m}\bigl(s_m^0 + (1-\epsilon_m)v_m^0\bigr)}{\alpha_f + d_f}\dfrac{N_m^*}{N_f^*} & 0 \end{pmatrix},$$

whose spectral radius is the geometric mean of the two off-diagonal entries; the population-size ratios cancel in their product. The square root records that it takes two generations (female to male to female) for an infection to return to the same sex. The local stability statement is the van den Driessche–Watmough threshold theorem. The one-sex coverage bound follows by setting the other sex's factor to its unvaccinated value and solving $\mathcal R_0^2(1 - \epsilon_k v_k^0) < 1$. Which sex to prioritize under a limited stockpile is not decided by $\mathcal R_c$ alone; it depends on asymmetric transmissibility and on sex-specific disease burden in the objective.

Derived here, not stated in the source. By (3), $s_k^0 + (1-\epsilon_k)v_k^0 = 1 - \epsilon_k v_k^0$, and $v_k^0 = u_k/(u_k + d_k + \theta_k) > 0$ for $u_k > 0$, so for $\epsilon_k > 0$ each factor of $\mathcal R_c^2$ in (5) is $\mathcal R_0^2$'s factor times a number below $1$; when both transmission rates are positive, $\mathcal R_0 > 0$ and $\mathcal R_c(u_f, u_m) < \mathcal R_0$. Without these conditions the inequality fails: if $\beta_{f\to m} = 0$ or $\beta_{m\to f} = 0$, then $\mathcal R_c(u_f, u_m) = \mathcal R_0 = 0$ for all vaccination rates; and if $\epsilon_f = \epsilon_m = 0$, then $s_k^0 + v_k^0 = 1$, so $\mathcal R_c(u_f, u_m) = \mathcal R_0$.

## Sources

- F. Saldaña, V. Steindorf, A. K. Srivastav, N. Stollenwerk, M. Aguiar, "Optimal vaccine allocation for the control of sexually transmitted infections", *Journal of Mathematical Biology* 86 (2023), model (1)–(2), Eqs. (3)–(6) and Theorem 1. <https://doi.org/10.1007/s00285-023-01910-y> (PMC10103681).
