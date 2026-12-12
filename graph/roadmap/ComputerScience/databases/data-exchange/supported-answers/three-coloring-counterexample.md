# Three-colorability as failure of supported certainty

Let $H=(V,E)$ be a finite graph. Use unary source relations $V_s,C_s$ and a binary source relation $E_s$. Encode $H$ by the facts $V_s(u)$ for its vertices, $E_s(u,v)$ for its edges, and $C_s(r),C_s(g),C_s(b)$ for three distinct color constants. Use the following fixed source-to-target rules, with no target dependencies:

$$
\begin{aligned}
 C_s(x)&\to C_t(x),\\
 E_s(x,y)&\to E_t(x,y),\\
 V_s(x)&\to\exists z\,P(x,z).
\end{aligned}
$$

Here $P(x,z)$ records the color assigned to a vertex. Let $Q$ be the Boolean query

$$
\begin{aligned}
 &\bigl(\exists x\,y\;(P(x,y)\land\neg C_t(y))\bigr)\\
 {}\lor{}&\bigl(\exists x\,y\,z\;(E_t(x,y)\land P(x,z)\land P(y,z))\bigr).
\end{aligned}
$$

Then $H$ admits a proper three-coloring if and only if the empty tuple is **not** a supported certain answer to $Q$ on this source database. The first disjunct detects a value outside the three colors; the second detects an edge whose endpoints have a common color.

## Depends on

- [Supported certain answers](supported-certain-answers.md)
- [Data exchange settings](data-exchange-setting.md)
- [Graph three-colorability](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/graph-3-coloring/part-01/col3-dec.md)

## Proof depends on

- [Existential choices for frontier tuples](existential-choice.md)
- [Supported solutions](supported-solution.md)

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), §4, proof of Theorem 8, pp. 261–262 (source instance, rules, Boolean query and equivalence with three-colorability).
