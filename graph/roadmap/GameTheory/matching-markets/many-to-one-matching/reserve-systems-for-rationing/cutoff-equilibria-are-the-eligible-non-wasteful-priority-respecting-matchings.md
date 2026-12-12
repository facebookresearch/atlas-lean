# Cutoff equilibria are the eligible, non-wasteful, priority-respecting matchings

When every category has a reserved unit, the matchings supported by some cutoff vector as cutoff equilibria are exactly those that comply with eligibility requirements, are non-wasteful and respect priorities.

**Theorem.** Let a [reserve system](reserve-systems-and-cutoff-equilibria.md) have at least one reserved unit in every category, $r_c \ge 1$ for all $c \in C$, and let $\mu$ be a matching, so that $|\mu^{-1}(c)| \le r_c$ for every $c \in C$. Then $\mu$ complies with eligibility requirements, is non-wasteful and respects priorities if and only if there is a cutoff vector $f$ such that $(f, \mu)$ is a cutoff equilibrium.

## Remarks

The source's claims beyond the statement above.

- The source states the theorem without the assumption $r_c \ge 1$: "For any matching $\mu \in \mathcal{M}$ that complies with eligibility requirements, is non-wasteful, and respects priorities, there exists a cutoff vector $f \in \mathcal{F}$ that supports the pair $(f, \mu)$ as a cutoff equilibrium. Conversely, for any cutoff equilibrium $(f, \mu) \in \mathcal{F} \times \mathcal{M}$, matching $\mu$ complies with eligibility requirements, is non-wasteful, and respects priorities." (Section 3.4, Theorem 1).

## Sources

- Parag A. Pathak, Tayfun Sönmez, M. Utku Ünver and M. Bumin Yenmez, "Fair allocation of vaccines, ventilators and antiviral treatments: Leaving no ethical value behind in health care rationing", Management Science (2024), Section 3.4, Theorem 1, and its proof in Appendix C.1; read in the authors' arXiv version (arXiv:2008.00374v3, marked forthcoming in Management Science), as numbered there. <https://doi.org/10.1287/mnsc.2022.00930>
