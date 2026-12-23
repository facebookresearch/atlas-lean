# Ranked queries

Let $Q$ be a Boolean positive existential formula over a finite relational vocabulary, with distinct names for distinct bound variables. The expression $Q$ is ranked if it contains no constants and its variables admit a partial order $\preceq$ for which every atom lists its arguments in strictly increasing order. Precisely, in an atom $R(x_1,\ldots,x_k)$ of arity $k$, every pair of positions $1\le i<j\le k$ must satisfy $x_i\preceq x_j$ and $x_i\ne x_j$.

## Depends on

- [Positive relational algebra = unions of conjunctive queries = positive existential calculus](../relational-calculus/positive-relational-algebra-unions-of-conjunctive-queries-po.md)

## Proof depends on

None.

## Sources

- N. Dalvi and D. Suciu, "The dichotomy of probabilistic inference for unions of conjunctive queries", Journal of the ACM 59(6), Article 30 (2012), authors' copy https://homes.cs.washington.edu/~suciu/jacm-dichotomy.pdf, Section 4.1, Definition 4.1.
