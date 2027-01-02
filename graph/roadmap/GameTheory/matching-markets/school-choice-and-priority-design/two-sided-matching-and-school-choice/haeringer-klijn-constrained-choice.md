# Constrained school choice

When students may list at most $k$ schools, with $k$ at least two and smaller than the number of schools, under student-proposing deferred acceptance, every pure-strategy Nash equilibrium outcome is stable for every preference profile if and only if the priority structure is Ergin-acyclic.

**Setting.** A school choice problem has finite sets $I$ of students and $S$ of schools, capacities $q_s\geq1$ and strict priorities $\succ_s$. Fix a list length $k$ with $1\leq k<|S|$. In the constrained deferred acceptance game, each student reports a strict ranking of at most $k$ schools and the outcome is student-proposing deferred acceptance applied to the reports, under complete information. An Ergin cycle consists of distinct schools $a,b$ and distinct students $i,j,l$ with $i\succ_a j\succ_a l$ and $l\succ_b i$, together with disjoint sets $N_a\subseteq\{h\neq i,j,l:h\succ_a j\}$ and $N_b\subseteq\{h\neq i,j,l:h\succ_b i\}$ with $|N_a|=q_a-1$ and $|N_b|=q_b-1$; the priority structure is Ergin-acyclic if it has no Ergin cycle.

**Theorem (Haeringer and Klijn 2009).** For $k=1$, the outcomes of pure-strategy Nash equilibria are exactly the stable matchings for every priority structure. For $2\le k<|S|$, the following are equivalent:

- for every profile of true preferences, every pure-strategy Nash equilibrium outcome is stable with respect to true preferences and priorities;
- the priority structure $(\succ,q)$ is Ergin-acyclic.

## Expansion

- Show that under Ergin-acyclicity any equilibrium outcome with justified envy admits a profitable deviation in which the envious student lists the envied school within her $k$ slots.
- Conversely, from an Ergin cycle construct preferences and a strategy profile in which the cycle's students are locked into an unstable outcome that is a Nash equilibrium because of the list-length constraint.
- Verify the scarcity sets make the constructed outcome feasible at the schools in the cycle.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Haeringer and F. Klijn, Constrained school choice, Journal of Economic Theory 144(5) (2009) 1921-1947: [doi:10.1016/j.jet.2009.05.002](https://doi.org/10.1016/j.jet.2009.05.002).
