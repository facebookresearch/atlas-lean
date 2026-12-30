# Strict core of a Kelso–Crawford market

Consider a [Kelso–Crawford market](kelso-crawford-job-matching-market.md) with a finite set $W$ of workers and a set $F$ of firms with decidable equality. An allocation $(\mu,s)$ assigns each worker to at most one firm and gives a salary vector $s \in \mathbb{R}^W$. Let $v_w$ be worker $w$'s utility: $u_w(g,s_w)$ if assigned to firm $g$, and the reservation utility $b_w$ otherwise. For each firm $f$, write $A_f$ for its assigned workers and $p_f$ for its profit:

$$
p_f = y_f(A_f) - \sum_{w \in A_f} s_w.
$$

The allocation belongs to the **strict core** if and only if it is [individually rational](kelso-crawford-individually-rational-allocation.md) and no firm $f \in F$, set $A \subseteq W$ (possibly empty) and salary vector $r \in \mathbb{R}^W$ satisfy all of the following:

- Each $w \in A$ receives a feasible salary $r_w \in S(f,w)$.
- Each $w \in A$ is weakly better off: $u_w(f,r_w) \ge v_w$.
- The firm is weakly better off: $y_f(A) - \sum_{w \in A} r_w \ge p_f$.
- At least one of these utility or profit inequalities is strict.

## Sources

- This definition is introduced here as a variant of the strict core in Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", *Econometrica* 50(6):1483–1504, 1982, [doi:10.2307/1913392](https://doi.org/10.2307/1913392), Sections 2–3 (pp. 1484–1488) (not read; unverified).
