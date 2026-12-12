# Erdős Problem 833, as a statement

There is a real $c > 0$ such that for every natural number $r \ge 2$,
every $n$ and every hypergraph $H$ on the vertex set $\{0, \dots, n-1\}$ (a finite set of edges,
each a set of exactly $r$ vertices) that is $3$-colorable but not $2$-colorable, some vertex lies
in at least $(1 + c)^r$ edges of $H$.

Erdős and Lovász state as their Theorem 2: "A $(k + 1)$-chromatic $r$-uniform hypergraph contains an
edge which is intersected by at least $k^{r-1}/4$ other edges. Thus, the valency of at least one
vertex is $> k^{r-1}/4r$." With $k = 2$, a hypergraph as above has a vertex in more than
$2^{r-1}/(4r)$ edges. erdosproblems.com/833 states: "This was solved by Erdős and Lovász [ErLo75],
who proved in particular that there is a vertex contained in at least $\frac{2^{r-1}}{4r}$ many
edges."

As of 7 December 2026, the Lean statement `threeChromaticHighDegreeVertex_holds` is proved in this
library (Lean 4, Mathlib commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842; axiom check: only
`propext`, `Classical.choice`, `Quot.sound`, as verified at commit
398e3c3677d0b7ad804cbe247d1529e838b1a9ee). Its refereed source, in the form quoted above, is P.
Erdős and L. Lovász, Colloq. Math. Soc. János Bolyai 10 (1975), 609–627, Theorem 2.

## Sources

- P. Erdős and L. Lovász, Problems and results on 3-chromatic hypergraphs and some related questions, Infinite and finite sets (Colloq. Keszthely, 1973), Colloq. Math. Soc. János Bolyai 10 (1975), 609–627, Theorem 2, https://users.renyi.hu/~p_erdos/1975-34.pdf; T. F. Bloom, Erdős Problems, Problem #833, https://www.erdosproblems.com/833 (status record: teorth/erdosproblems at commit 7d339eaf336c38d06859b3eb533efacc4b9e7cc3, data/problems.yaml, lines 15675–15679, informal status "proved", last update 2025-08-31).
