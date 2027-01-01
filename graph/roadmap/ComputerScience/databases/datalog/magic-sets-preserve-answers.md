# Magic-set rewriting preserves Datalog answers

Let $P$ be a Datalog program and $q$ a single safe query rule
$Q(\bar u)\leftarrow G(\bar v)$ with a fresh output predicate $Q$ and an intensional predicate
$G$ of $P$. The tuple $\bar v$ can have constants in any set of positions, including none.
Let $(P^m,q^m)$ be the generalized supplementary magic rewriting for any fixed choice of
body orders in the adorned rules.

Assume $P$ and $q$ use the same fixed-arity signature. For every finite instance $I$ over
the extensional schema of $P$, the two queries return exactly the same tuples:

$$
(P^m\cup\{q^m\})(I)(Q)=(P\cup\{q\})(I)(Q).
$$

Here $H(I)(Q)$ denotes the relation for $Q$ in the minimum model of a program $H$ containing
$I$. Auxiliary request predicates without defining rules have empty input.

## Depends on

- [Adorned Datalog queries](adorned-datalog-queries.md)
- [Generalized supplementary magic for Datalog](generalized-supplementary-magic.md)
- [Min Model](min-model.md)

## Proof depends on

- [Least model equals least fixpoint for Datalog](least-model-equals-least-fixpoint-for-datalog.md)

## Sources

- S. Abiteboul, R. Hull and V. Vianu, [*Foundations of Databases*](http://webdam.inria.fr/Alice/pdfs/all.pdf), Addison-Wesley, 1995, §§3.1–3.3 (pp. 31–34), §12.1 (pp. 276–277), Definition 12.2.1 (p. 279), §13.2 (pp. 317–318) and §13.3, Theorem 13.3.1(a) (p. 327).
