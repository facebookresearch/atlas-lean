# Linear-time solution of the unconstrained dating problem

In the setting of the [weighted least-squares dating criterion](weighted-least-squares-dating-criterion.md), let $n \ge 2$ and let a rooted binary tree have internal nodes $1, \dots, n-1$ with root $1$ and tips $n, \dots, 2n-1$ of known date, with parent map $a$ satisfying $a(i) \in \{1, \dots, n-1\}$ and $a(i) < i$ for every node $i \ge 2$, and with each internal node $i$ having exactly two children, the nodes $j$ with $a(j) = i$. With branch lengths $b_i$, weights $w_i > 0$ and the criterion

$$\varphi(\omega, t) = \sum_{i=2}^{2n-1} w_i\bigl(b_i - \omega(t_i - t_{a(i)})\bigr)^2,$$

a procedure using at most $60n$ arithmetic operations computes a rate $\hat\omega$ and dates $\hat t_1, \dots, \hat t_{n-1}$ for a rate floor $\omega_{\min} > 0$; when two tip dates differ, $(\hat\omega, \hat t)$ minimizes $\varphi$ over $\omega \ge \omega_{\min}$ and $t \in \mathbb R^{n-1}$:

1. For fixed $\omega > 0$, the stationarity conditions $\partial\varphi/\partial t_i = 0$ say that each internal date is the weighted average of the dates implied by its neighbours: with children $s_1, s_2$ of $i$,

$$t_i \;=\; \frac{w_{s_1}\bigl(t_{s_1} - \tfrac{b_{s_1}}{\omega}\bigr) + w_{s_2}\bigl(t_{s_2} - \tfrac{b_{s_2}}{\omega}\bigr) + w_i\bigl(t_{a(i)} + \tfrac{b_i}{\omega}\bigr)}{w_{s_1} + w_{s_2} + w_i},$$

where the last term is absent at the root.
2. Eliminating dates from the tips upward expresses each internal date in terms of its parent's, $t_i = x_i t_{a(i)} + y_i + z_i/\omega$, and substituting from the root downward gives $t_i(\omega) = u_i + v_i/\omega$ for every node, with $u_i = t_i$ and $v_i = 0$ at tips, all coefficients found in two tree traversals. For each $\omega > 0$, these internal dates are the unique minimizer of $\varphi(\omega, \cdot)$ over the internal dates, the tip dates being fixed.
3. Substituting gives the profile criterion $\varphi(\omega) = \sum_i w_i\bigl(b_i - (v_i - v_{a(i)}) - \omega(u_i - u_{a(i)})\bigr)^2$, a quadratic in $\omega$ with leading coefficient $D = \sum_i w_i\,(u_i - u_{a(i)})^2$. If two tip dates differ, then $D > 0$ and the unconstrained minimizer is

$$\omega_0 \;=\; \frac{\sum_i w_i\,(u_i - u_{a(i)})\,\bigl(b_i - v_i + v_{a(i)}\bigr)}{D},$$

the minimizer over $\omega \ge \omega_{\min}$ is unique, with $\hat\omega = \max(\omega_0, \omega_{\min})$ and $\hat t_i = u_i + v_i/\hat\omega$, and, without a floor, a minimizer over $\omega > 0$ exists exactly when $\omega_0 > 0$, and it is $(\omega_0, u + v/\omega_0)$.

If all tips have the same date, then every $u_i$ equals that date, $D = 0$, and every value of $\varphi$ at a rate $\omega > 0$ is also attained at any other rate $\omega' > 0$.

## Expansion

Statement prerequisites:

- [Weighted least-squares dating criterion](weighted-least-squares-dating-criterion.md)

## Sources

- T.-H. To, M. Jung, S. Lycett, O. Gascuel, "Fast dating using least-squares criteria and algorithms", *Systematic Biology* 65(1) (2016) 82–97, Sections "Linear Dating (LD) Algorithm, Without Constraints" (Equations (5)–(7)) and "Estimating the Root Position for Unrooted Trees" (Equation (9)), <https://doi.org/10.1093/sysbio/syv068> (PMC4678253).
