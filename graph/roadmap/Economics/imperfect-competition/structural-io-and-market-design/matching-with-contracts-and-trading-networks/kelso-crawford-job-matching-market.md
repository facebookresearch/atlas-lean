# Kelso–Crawford job-matching market with gross substitutes

Let $F$ index firms and $W$ index workers. Neither set need be finite or nonempty. A **Kelso–Crawford market** specifies:

- For each firm $f$ and worker $w$, a finite, possibly empty grid $S(f,w) \subseteq \mathbb{R}$ of feasible salaries.
- For each worker $w$, a reservation utility $b_w \in \mathbb{R}$ when unemployed and, for each firm $f$, a utility $u_w(f,t) \in \mathbb{R}$ strictly increasing in the real salary $t$.
- For each firm $f$, a gross product $y_f(A) \in \mathbb{R}$ for each finite set $A \subseteq W$ and a chosen finite hiring set $C_f(s)$ for every salary vector $s \in \mathbb{R}^W$.

The choice $C_f(s)$ must maximize the firm's profit

$$
y_f(A) - \sum_{w \in A} s_w
$$

over all finite $A \subseteq W$, including the empty set. The choice is specified even for salaries outside the grids. It must satisfy **gross substitutes**: for every firm $f$ and all salary vectors $s \le s'$ coordinatewise,

$$
w \in C_f(s), \quad s_w = s'_w \quad\Longrightarrow\quad w \in C_f(s').
$$

## Sources

- This definition is introduced here as a variant of the job-matching market in Alexander S. Kelso Jr. and Vincent P. Crawford, "Job Matching, Coalition Formation, and Gross Substitutes", *Econometrica* 50(6):1483–1504, 1982, [doi:10.2307/1913392](https://doi.org/10.2307/1913392), Sections 2–3 (pp. 1484–1488) (not read; unverified).
