# Supported certain answers

Let $I$ be a source database for a data exchange setting $\mathcal S$, and let $Q(\bar x)$ be a first-order query over its target schema. Write $\mathrm{SSol}(I,\mathcal S)$ for the set of supported solutions. The *supported certain answers* are

$$
\mathrm{scert}_{\mathcal S}(I,Q)=\bigcap_{J\in\mathrm{SSol}(I,\mathcal S)} Q(J).
$$

Here $Q(J)$ consists of the tuples of length $|\bar x|$ from the terms occurring in $J$ that satisfy the query. Quantifiers range over those terms, without adjoining constants that occur only in the formula. For a candidate tuple of constants, membership requires that **every** supported solution return it; this universal condition is vacuous when there is no supported solution. For a Boolean query the candidate is the empty tuple, which a solution returns exactly when the query is true there.

## Depends on

- [Supported solutions](supported-solution.md)
- [Relational calculus queries](../../relational-calculus/relational-calculus-and-domain-independence.md)
- [Active domain of a database](../../conjunctive-queries/database-active-domain.md)

## Proof depends on

None.

## Sources

- M. Calautti, S. Greco, C. Molinaro and I. Trubitsyna, [“Querying Data Exchange Settings Beyond Positive Queries”](https://doi.org/10.1017/S1471068423000339), *Theory and Practice of Logic Programming* **24** (2024), §2, p. 254 and footnote 1 (query evaluation); §3, Definition 4, p. 256 (intersection); §4, p. 259 (candidate tuples).
