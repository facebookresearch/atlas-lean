# Individually rational allocations in a Kelso–Crawford market

Consider a [Kelso–Crawford market](kelso-crawford-job-matching-market.md) with a finite set $W$ of workers and a set $F$ of firms with decidable equality. An allocation $(\mu,s)$ assigns each worker $w$ either to one firm $\mu(w)$ or to unemployment and specifies salaries $s \in \mathbb{R}^W$. Salaries of unemployed workers play no role.

Write $A_f$ for the workers assigned to firm $f$. The allocation is **individually rational** if and only if both conditions hold:

- Every worker $w$ assigned to a firm $f$ receives a feasible salary $s_w \in S(f,w)$ and utility $u_w(f,s_w) \ge b_w$, where $b_w$ is the worker's utility of unemployment.
- Each firm's profit is at least its gross product from hiring nobody:

    $$
    y_f(A_f) - \sum_{w \in A_f} s_w \ge y_f(\varnothing) \qquad (f \in F).
    $$

## Sources

- This definition is introduced here as a variant of individual rationality in Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", *Econometrica* 50(6):1483–1504, 1982, [doi:10.2307/1913392](https://doi.org/10.2307/1913392), Sections 2–3 (pp. 1484–1488) (not read; unverified).
