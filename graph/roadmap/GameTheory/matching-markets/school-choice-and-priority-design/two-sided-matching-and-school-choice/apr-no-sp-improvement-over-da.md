# Strategy-proofness versus efficiency with indifferences

When school priorities have ties broken by any fixed rule, no strategy-proof mechanism Pareto dominates student-proposing deferred acceptance with that tie-breaking, even though its outcomes may be Pareto inefficient.

**Setting.** A school choice problem has finite sets of students and schools, capacities $q_s\geq1$, weak priorities $\succsim_s$ and strict student preferences. A tie-breaking rule $\tau$ fixes, for each school, a strict priority order refining $\succsim_s$ (single tie-breaking uses one common order of students, multiple tie-breaking school-specific orders). $\mathrm{DA}^\tau$ is student-proposing deferred acceptance with the tie-broken priorities. A mechanism $\psi$ dominates a mechanism $\varphi$ if for every profile every student weakly prefers $\psi$ to $\varphi$, and for some profile some student strictly prefers $\psi$.

**Theorem (Abdulkadiroglu, Pathak and Roth 2009).** For every tie-breaking rule $\tau$, there is no strategy-proof mechanism that dominates $\mathrm{DA}^\tau$.

## Expansion

- Suppose a strategy-proof $\psi$ dominates $\mathrm{DA}^\tau$, and fix a profile at which some student strictly gains under $\psi$.
- Truncate the preferences of one student who gains so that her $\psi$ assignment becomes her last acceptable choice. By strategy-proofness she keeps this assignment under $\psi$, while $\mathrm{DA}^\tau$ leaves her unmatched at the truncated profile.
- At the truncated profile every student weakly prefers $\psi$ to $\mathrm{DA}^\tau$, so all students matched by $\mathrm{DA}^\tau$ stay matched and the truncated student is matched in addition. Hence some school gets more students under $\psi$ than under $\mathrm{DA}^\tau$. It has a free seat under $\mathrm{DA}^\tau$, and a student who is there only under $\psi$ strictly prefers it to her assignment, contradicting the non-wastefulness, and so the stability, of $\mathrm{DA}^\tau$ for the tie-broken priorities.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Abdulkadiroglu, P. A. Pathak and A. E. Roth, Strategy-Proofness versus Efficiency in Matching with Indifferences: Redesigning the NYC High School Match, American Economic Review 99(5) (2009) 1954-1978: [doi:10.1257/aer.99.5.1954](https://doi.org/10.1257/aer.99.5.1954).
- Related record (working-paper version): [NBER Working Paper 14864](https://doi.org/10.3386/w14864).
