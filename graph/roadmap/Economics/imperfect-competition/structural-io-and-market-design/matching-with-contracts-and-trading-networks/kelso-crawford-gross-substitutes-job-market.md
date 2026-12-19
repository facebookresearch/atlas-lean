# Kelso–Crawford many-to-one job-matching market with gross substitutes

The Kelso–Crawford job-matching model pairs firms and workers with endogenous salaries, requiring the hiring set each firm chooses at each salary vector to satisfy the gross-substitutes condition as wages vary.

For sets of firms $F$ and workers $W$, not necessarily finite, a **Kelso–Crawford job-matching market** consists of:

- a finite set $S(f, w) \subseteq \mathbb{R}$ of feasible salaries for each pair $(f, w) \in F \times W$;
- each worker $w$'s utility $u_w(f, s)$ of working for firm $f$ at salary $s$, strictly increasing in $s$, and her utility of unemployment;
- each firm $f$'s gross product $y_f(A)$ of each finite set $A \subseteq W$ of workers, its profit from hiring $A$ at the salary vector $s : W \to \mathbb{R}$ being $y_f(A) - \sum_{w \in A} s_w$;
- for each firm $f$ and salary vector $s$, a chosen hiring set $C_f(s)$ that maximizes this profit over all finite sets of workers;
- the **gross-substitutes condition** on these chosen sets: for every firm $f$ and every pair of salary vectors $s \le s'$ (coordinatewise), every worker $w \in C_f(s)$ whose salary did not change ($s_w = s'_w$) belongs to $C_f(s')$:

    $$
    s \le s', \quad w \in C_f(s), \quad s_w = s'_w \implies w \in C_f(s').
    $$

## Sources

- Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", *Econometrica* 50(6):1483–1504, 1982, [doi:10.2307/1913392](https://doi.org/10.2307/1913392), Sections 2–3 (pp. 1484–1488). Kelso and Crawford state the model with finitely many firms and workers and integer salaries, a utility strictly increasing and continuous in the salary, conditions (MP) and (NFL) on gross products, and the gross-substitutes condition (GS) on the set of all profit-maximizing sets of workers (Section 2, pp. 1486–1488); the market above, with the condition on the chosen sets, is introduced here.
