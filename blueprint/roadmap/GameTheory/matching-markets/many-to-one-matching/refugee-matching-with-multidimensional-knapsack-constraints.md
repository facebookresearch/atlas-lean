# Refugee matching with multidimensional knapsack constraints

There are finite sets $F$ of refugee families, $L$ of localities, containing a null locality $\varnothing$ that stands for being unmatched, and $D$ of dimensions. Family $f$ has a size $(\nu^d_f)_{d \in D} \in \mathbb Z_{\ge 0}^{D} \setminus \{0\}$ and locality $\ell$ a capacity $(\kappa^d_\ell)_{d \in D}$, each $\kappa^d_\ell$ a nonnegative integer or $+\infty$, with $\kappa^d_\varnothing = +\infty$ for every $d$. Locality $\ell$ *can accommodate* a set $G \subseteq F$ if $\sum_{g \in G} \nu^d_g \le \kappa^d_\ell$ for every $d \in D$, and it can accommodate $f$ *alongside* $G \subseteq F \setminus \{f\}$ if it can accommodate $G \cup \{f\}$. Every family can be accommodated on its own by some locality other than $\varnothing$.

A *matching* $\mu$ assigns each family $f$ a locality $\mu(f) \in L$, and each locality $\ell$ the set $\mu(\ell) = \{f : \mu(f) = \ell\}$, such that every locality can accommodate $\mu(\ell)$. Each family $f$ has a strict preference $\succ_f$ over $L$ that ranks $\varnothing$ last; write $\ell \succeq_f \ell'$ when $\ell \succ_f \ell'$ or $\ell = \ell'$. Each locality has a strict priority order over families that ranks first the families it can accommodate on their own. A matching $\mu$ *Pareto dominates* $\mu'$ if $\mu(f) \succeq_f \mu'(f)$ for all $f$ and $\mu(f) \succ_f \mu'(f)$ for some $f$; write $\mu \succeq \mu'$ when $\mu$ Pareto dominates $\mu'$ or $\mu = \mu'$.

With the families, sizes, localities, capacities and priorities fixed, a *mechanism* $\varphi$ maps each preference profile $\succ = (\succ_f)_{f \in F}$ to a matching. It is *strategy-proof* if no family $f$ has a report $\succ'_f$ with $\varphi(\succ'_f, \succ_{-f})(f) \succ_f \varphi(\succ)(f)$.

Fix an *endowment*, a matching $\mu^E$. A matching $\mu$ is *individually rational* if $\mu \succeq \mu^E$. Given a matching $\mu$, a *Pareto-improving chain* is a sequence $(f_1, \ell_1, f_2, \ell_2, \dots, f_n, \ell_n)$ of distinct families and distinct localities such that

- $\ell_1 \succ_{f_1} \mu(f_1)$;
- for $i = 2, \dots, n$, $\ell_{i-1}$ can accommodate $f_{i-1}$ alongside $\mu(\ell_{i-1}) \setminus \{f_i\}$, and $\ell_i \succ_{f_i} \ell_{i-1} = \mu(f_i)$;
- $\ell_n$ can accommodate $f_n$ alongside $\mu(\ell_n) \setminus \{f_1\}$.

A matching is *chain-efficient* if it has no Pareto-improving chain, and a mechanism is individually rational or chain-efficient if every matching it selects is.

## Remarks

The source takes every capacity of a locality other than the null locality to be a nonnegative integer; allowing $+\infty$ for such localities generalises it.

## Sources

- David Delacrétaz, Scott Duke Kominers and Alexander Teytelboym, "Matching mechanisms for refugee resettlement", American Economic Review 113 (2023), 2689–2717, Section II (the model, whose capacities of localities other than the null locality are nonnegative integers; see the remarks) and Section III.B (endowments, individual rationality, Definitions 1–2); read in the published article. <https://doi.org/10.1257/aer.20210096>
