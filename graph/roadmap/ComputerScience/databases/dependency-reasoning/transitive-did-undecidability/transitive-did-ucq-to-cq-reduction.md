# The tiling encoding over a transitive relation can use one conjunctive query

The fixed tiling reduction with a union of conjunctive queries can be translated to one conjunctive query while keeping the distinguished transitive relation binary and keeping all constraints as disjunctive inclusion dependencies.

**Lemma.** Let $\sigma$, $\Sigma$, $Q = \bigvee_{i=1}^m \exists \vec x_i\, Q_i(\vec x_i)$ and $F_0(\vec c)$ be the fixed signature, dependencies, union of conjunctive queries and input facts of the [tiling encoding](transitive-did-tiling-reduction.md), and assume that $H \cup V$ is nonempty, so that $Q$ has $m \ge 3$ disjuncts. There are a fixed expanded signature $\sigma' = \sigma'_B \sqcup \{S^+\}$, a fixed set $\Sigma'$ of disjunctive inclusion dependencies, a fixed conjunctive query $Q'$ over $\sigma'_B$, and an effective map $F_0(\vec c) \mapsto F'_0(\vec c)$ such that

$$
\mathrm{QA}^{tr}(F_0(\vec c), \Sigma, Q)
\quad\Longleftrightarrow\quad
\mathrm{QA}^{tr}(F'_0(\vec c), \Sigma', Q').
$$

The source obtains them from its Lemma E.6 with $S^0$ as the only flagged relation:

- **Signature.** $\sigma'$ keeps $S^+$, $K_i$ and $K'_i$, replaces $S^0$ by a ternary relation $\widehat S^0$ whose last position is a flag, and adds a ternary relation $\mathrm{Or}$ and a unary relation $\mathrm{True}$. Every relation of $\sigma'$ has arity at most two except $\widehat S^0$ and $\mathrm{Or}$.
- **Dependencies.** $\Sigma'$ consists of the three dependencies of $\Sigma$ with $S^+$ in the body, unchanged, and of $\widehat S^0(x, y, b) \to \exists z\, \widehat S^0(y, z, b)$ and $\widehat S^0(x, y, b) \to S^+(x, y)$.
- **Query.** $Q'$ is the conjunctive query displayed below, where $Q'_i(\vec x_i, z_i)$ is obtained from $Q_i$ by replacing each atom $S^0(u, v)$ with $\widehat S^0(u, v, z_i)$. It does not mention $S^+$.
- **Facts.** For two fresh elements $t$ and $f$, $F'_0(\vec c)$ consists of $\mathrm{True}(t)$; the facts $\mathrm{Or}(b, b', b \vee b')$ for $b, b' \in \{f, t\}$, reading $f$ as false and $t$ as true; the facts of $F_0(\vec c)$, with each $S^0(a, a')$ replaced by $\widehat S^0(a, a', t)$; and the pseudo-facts $\widehat S^0(f, f, f)$, $S^+(f, f)$, $K_i(f, f)$ and $K'_i(f)$ for every color.

$$
Q' = \exists z_1 \ldots z_m\, z'_1 \ldots z'_{m-1}\, \vec x_1 \ldots \vec x_m\;
\mathrm{Or}(z_1, z_2, z'_1) \wedge \mathrm{Or}(z'_1, z_3, z'_2) \wedge \cdots \wedge \mathrm{Or}(z'_{m-2}, z_m, z'_{m-1}) \wedge \mathrm{True}(z'_{m-1}) \wedge \bigwedge_{i=1}^{m} Q'_i(\vec x_i, z_i).
$$

## Depends on

- [Encoding quadrant tiling with disjunctive inclusion dependencies over a transitive relation](transitive-did-tiling-reduction.md)
- [Disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Query answering with transitive relations, transitive closure and linear orders](../query-answering-over-transitive-and-ordered-data.md)

## Proof depends on

None.

## Proof outline

The pseudo-facts give every disjunct a match with its flag at $f$, so the $\mathrm{Or}$-atoms and $\mathrm{True}(z'_{m-1})$ make $Q'$ match exactly when some disjunct matches with its flag at $t$, that is, when the facts flagged $t$, read without their flag, satisfy $Q$. The source proves this first for a general UCQ (Lemma E.1) and then with the special relations $S^+$, $K_i$ and $K'_i$ left unflagged (Lemma E.6).

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): Lemma E.1 with its proof in Appendix E.1, pp. 255–257, Lemma E.6 with its proof in Appendix E.3, pp. 258–260, and its application to Theorem 6.2 in Appendix E.5.1, p. 261.
