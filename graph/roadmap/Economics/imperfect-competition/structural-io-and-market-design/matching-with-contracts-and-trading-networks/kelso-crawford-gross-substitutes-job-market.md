# Kelso–Crawford many-to-one job-matching market with gross substitutes

The Kelso–Crawford job-matching model pairs firms and workers with endogenous salaries, requiring each firm's optimal hiring correspondence to satisfy the gross-substitutes condition as wages vary.

A **Kelso–Crawford job-matching market** consists of:

- finite disjoint sets of firms $F$ and workers $W$, a bounded discrete grid of feasible salaries $S(f, w)$ for each pair $(f, w) \in F \times W$, and each worker $w$'s utility $u_w(f, s)$ strictly increasing in salary $s$ (together with an unemployment reservation utility);
- each firm $f$'s quasilinear profit $y_f(A) - \sum_{w \in A} s_w$ over subsets $A \subseteq W$ and salary vectors $s \in \mathbb{R}^W$, yielding a chosen hiring set $C_f(s) \subseteq W$ maximizing $f$'s net profit at salary vector $s$;
- the **gross-substitutes condition**: for every firm $f$ and every pair of salary vectors $s \le s'$ (coordinatewise), every worker $w \in C_f(s)$ whose salary did not increase ($s_w = s'_w$) remains hired:

    $$
    s \le s', \quad w \in C_f(s), \quad s_w = s'_w \implies w \in C_f(s').
    $$

An individually rational allocation $(\mu, s)$ (assigning each worker to at most one firm at salary $s_w$) lies in the **strict core** (Kelso–Crawford's core) if no firm $f \in F$ and subset $A \subseteq W$ with feasible salaries can make every member of $\{f\} \cup A$ weakly better off and at least one member strictly better off.

## Depends on

None.

## Proof depends on

None.

## Sources

- Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", *Econometrica* 50(6):1483–1504, 1982, [doi:10.2307/1913392](https://doi.org/10.2307/1913392), Sections 2–3 (pp. 1484–1488).
