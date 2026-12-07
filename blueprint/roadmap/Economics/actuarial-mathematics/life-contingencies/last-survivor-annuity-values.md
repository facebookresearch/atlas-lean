# Last-survivor annuity values by inclusion–exclusion

Let $T_1, T_2 \ge 0$ be measurable lifetimes on the same probability space, possibly dependent. Fix finitely many instalments $k$, each with a payment time $t_k \ge 0$, a real benefit $c_k$ and a real discount factor $d_k$, and for a lifetime $T \ge 0$ let $a(T) = \mathbb{E}\bigl[\sum_k d_k c_k \mathbf{1}_{\{T > t_k\}}\bigr]$ be the expected present value of the instalments paid while $T$ is alive, a death at time $t_k$ earning nothing then. Then

$$a(\max(T_1, T_2)) = a(T_1) + a(T_2) - a(\min(T_1, T_2)):$$

the last-survivor value is the sum of the two single-life values minus the joint-life value. No independence is assumed: the joint-life term uses the actual minimum lifetime, not a product of single-life survival probabilities.

Proof: for each instalment, $\max(T_1, T_2) > t_k$ exactly when $T_1 > t_k$ or $T_2 > t_k$, and $\min(T_1, T_2) > t_k$ exactly when both hold, so by inclusion–exclusion $\mathbf{1}_{\{\max(T_1, T_2) > t_k\}} = \mathbf{1}_{\{T_1 > t_k\}} + \mathbf{1}_{\{T_2 > t_k\}} - \mathbf{1}_{\{\min(T_1, T_2) > t_k\}}$; multiply by $d_k c_k$, sum over $k$ and take expectations.

## Sources

- T. Struppeck, *Life Contingencies*, study note, Casualty Actuarial Society, section on joint lives, <https://www.casact.org/sites/default/files/2021-03/MAS-I_Struppeck.pdf>
