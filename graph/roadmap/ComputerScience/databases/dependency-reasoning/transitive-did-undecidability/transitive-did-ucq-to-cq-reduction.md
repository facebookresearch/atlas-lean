# The transitive-DID tiling reduction can use a conjunctive query

The fixed tiling reduction with a union of conjunctive queries can be translated to one conjunctive query while keeping the distinguished transitive relation binary and keeping all constraints as disjunctive inclusion dependencies.

**Lemma.** Let $\sigma$, $\Sigma$, $Q$ and $F_0(\vec c)$ be the fixed arity-two signature, DIDs, UCQ and input facts of the [transitive-DID tiling encoding](transitive-did-tiling-reduction.md). There are a fixed expanded signature $\sigma' = \sigma'_B \sqcup \{S^+\}$, a fixed set $\Sigma'$ of DIDs, a fixed CQ $Q'$ over $\sigma'_B$, and an effective map $F_0(\vec c) \mapsto F'_0(\vec c)$ such that

$$
\mathrm{QA}^{tr}(F_0(\vec c), \Sigma, Q)
\quad\Longleftrightarrow\quad
\mathrm{QA}^{tr}(F'_0(\vec c), \Sigma', Q').
$$

The translation leaves the distinguished relation $S^+$ and the color relations $K_i$ and $K'_i$ unchanged. It adds a Boolean flag only to $S^0$, making its copy in $\sigma'$ ternary, and adds a ternary relation $\mathrm{Or}$ and a unary relation $\mathrm{True}$. Thus every relation of $\sigma'$ has arity at most two except the flagged successor and $\mathrm{Or}$, which are ternary. The successor dependencies propagate the flag, pseudo-facts make every original disjunct match at false, and a conjunction of $\mathrm{Or}$-atoms together with $\mathrm{True}(t)$ requires at least one original disjunct to match at true. The resulting CQ does not mention $S^+$.

## Depends on

- [The transitive-DID encoding is equivalent to origin-constrained quadrant tiling](transitive-did-tiling-reduction.md)
- [Disjunctive inclusion dependencies](../disjunctive-inclusion-dependencies.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Query answering with transitive relations, transitive closure and linear orders](../query-answering-over-transitive-and-ordered-data.md)

## Proof depends on

None.

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): Lemma E.6 in Appendix E.3 and its application to Theorem 6.2 in Appendix E.5.1, pp. 258–261.
