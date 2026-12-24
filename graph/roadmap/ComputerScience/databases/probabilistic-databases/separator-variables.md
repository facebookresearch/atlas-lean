# Separator variables for Boolean queries

Let $Q$ be a Boolean positive existential formula over a finite relational vocabulary, with distinct names for distinct bound variables. A variable $z$ separates $Q$ if $Q$ has the form $\exists z\,B$, the variable $z$ occurs in every relational atom of $B$, and for each relation symbol $R$ occurring in $B$ there is a position $1\le i_R\le\operatorname{arity}(R)$ at which every $R$-atom of $B$ has argument $z$. The position may depend on $R$, but not on the occurrence of the atom.

## Depends on

- [Positive relational algebra = unions of conjunctive queries = positive existential calculus](../relational-calculus/positive-relational-algebra-unions-of-conjunctive-queries-po.md)

## Proof depends on

None.

## Sources

- N. Dalvi and D. Suciu, "The dichotomy of probabilistic inference for unions of conjunctive queries", Journal of the ACM 59(6), Article 30 (2012), authors' copy https://homes.cs.washington.edu/~suciu/jacm-dichotomy.pdf, Section 3, Definition 3.2.
