# Cutoff equilibria are the eligible, non-wasteful, priority-respecting matchings

In a [reserve system](reserve-systems-and-cutoff-equilibria.md) in which every category has at least one reserved unit, $r_c \ge 1$ for all $c \in C$, a matching $\mu$ complies with eligibility requirements, is non-wasteful and respects priorities if and only if there is a cutoff vector $f$ such that $(f, \mu)$ is a cutoff equilibrium.

The page assumes $r_c \ge 1$ for every category $c \in C$; the source's Theorem 1 is stated without this assumption.

## Depends on

- [Reserve systems and cutoff equilibria](reserve-systems-and-cutoff-equilibria.md)

## Proof depends on

None among these pages.

*Axioms give an equilibrium.* For each $c$, let $f_c$ be the $\pi_c$-lowest member of $\mu^{-1}(c)$ if $|\mu^{-1}(c)| = r_c$, and $f_c = \varnothing$ otherwise. If category $c$ is full, $\mu^{-1}(c)$ is nonempty as $r_c \ge 1$, and $f_c$ is eligible for $c$ by eligibility compliance; otherwise $f_c = \varnothing$. So each $f_c \succeq_c \varnothing$, and condition 2 holds by construction. For condition 1, let $\mu(i) = c$. If $c$ is full, $i \succeq_c f_c$ by the choice of $f_c$; otherwise $f_c = \varnothing$ and $i \succ_c \varnothing$ by eligibility compliance. Either way $c \in B_i(f)$. Now let $c \in B_i(f)$ and suppose $\mu(i) = \varnothing$. Every $j \in \mu^{-1}(c)$ satisfies $j \succ_c i$ because $\mu$ respects priorities, so if $c$ is full then $f_c \succ_c i$, against $c \in B_i(f)$. So $c$ is not full and $f_c = \varnothing$, hence $i \succ_c \varnothing$ while $\mu(i) = \varnothing$, against non-wastefulness. So $\mu(i) \in B_i(f)$.

*An equilibrium satisfies the axioms.* Let $(f, \mu)$ be a cutoff equilibrium.

- If $\mu(i) = c$, then $c \in B_i(f)$, so $i \succeq_c f_c \succeq_c \varnothing$, and $i \succ_c \varnothing$ as $i \ne \varnothing$.
- If $\mu(i) = \varnothing$ and $i \succ_c \varnothing$, then $B_i(f) = \varnothing$ by condition 1, so $f_c \succ_c i \succ_c \varnothing$. Hence $f_c \ne \varnothing$, and $|\mu^{-1}(c)| = r_c$ by condition 2.
- If $\mu(i) = c$ and $\mu(i') = \varnothing$, then $i \succeq_c f_c$, and $B_{i'}(f) = \varnothing$ gives $f_c \succ_c i'$, so $i \succ_c i'$.

## Sources

- Parag A. Pathak, Tayfun Sönmez, M. Utku Ünver and M. Bumin Yenmez, "Fair allocation of vaccines, ventilators and antiviral treatments: Leaving no ethical value behind in health care rationing", Management Science (2024), Section 3.4, Theorem 1, and its proof in Appendix C.1; read in the authors' arXiv version (arXiv:2008.00374v3, marked forthcoming in Management Science), as numbered there. <https://doi.org/10.1287/mnsc.2022.00930>
