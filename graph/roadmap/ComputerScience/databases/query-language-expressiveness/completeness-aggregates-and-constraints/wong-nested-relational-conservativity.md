# Paredaens-Van Gucht and Wong: conservativity of the nested relational algebra

Nesting does not add expressive power for flat queries: every nested relational algebra query from flat relations to a flat relation is expressible in flat relational algebra, and more generally the nested relational calculus never needs intermediate set height above that of its input and output.

**Theorem (Paredaens and Van Gucht, 1992; Wong, 1996).** Let $\mathcal{NRC}$ be the nested relational calculus over a base type with equality: complex-object types are built from the base type by finite products and finite sets, and expressions comprise tuples and projections, the empty set, singletons, binary union, the big-union comprehension $\bigcup\{e_1 \mid x \in e_2\}$, conditionals and equality tests on the base type; there is no powerset operator. The *set height* of a type is its maximal nesting depth of set brackets, so a product of sets of base-type tuples has height $1$ without being a flat relation; a *flat relation type* is a type $\{b \times \cdots \times b\}$ of sets of tuples of the base type.

1. (Wong, conservative extension theorem) For every $h \ge 1$ and every $\mathcal{NRC}$ expression $e$ whose free variables and result all have types of set height at most $h$, there is an equivalent $\mathcal{NRC}$ expression all of whose subexpressions have types of set height at most $h$.
2. (Paredaens and Van Gucht; also the case $h = 1$ of item 1) Every query of the nested relational algebra, with nest and unnest but without powerset, from flat relations to a flat relation is expressible in flat relational algebra.

## Expansion

Wong's proof defines a strongly normalizing rewrite system on $\mathcal{NRC}$ expressions (beta-reduction for products, distribution of comprehension over union, flattening of nested comprehensions, and elimination of comprehensions over singletons and conditionals) and shows that a normal form contains no subexpression of type height greater than its free variables and result. The flat case is then the observation that height-one $\mathcal{NRC}$ coincides with relational algebra. Paredaens and Van Gucht obtained the flat case directly by an algebraic translation of nest and unnest operators.

Key unstated prerequisites needed before this node is ready for formalization:

- The syntax, type system and set height of the nested relational calculus without powerset.
- The rewrite system with its termination and confluence, and the height bound for normal forms.
- The identification of height-one nested relational calculus with flat relational algebra.

## Depends on

- [Relational algebra queries](../../relational-algebra/expr.md)
- [Codd's theorem: safe-range calculus equals relational algebra](../../relational-calculus/codd-s-theorem-safe-range-calculus-equals-relational-algebra.md)

## Proof depends on

- [Relational algebra queries](../../relational-algebra/expr.md)
- [Codd's theorem: safe-range calculus equals relational algebra](../../relational-calculus/codd-s-theorem-safe-range-calculus-equals-relational-algebra.md)

## Sources

- J. Paredaens and D. Van Gucht, "Converting nested algebra expressions into flat algebra expressions", ACM Transactions on Database Systems 17(1) (1992), pp. 65–93, [doi:10.1145/128765.128768](https://doi.org/10.1145/128765.128768) (main theorem: flat-to-flat nested algebra queries are expressible in flat relational algebra).
- L. Wong, "Normal forms and conservative extension properties for query languages over collection types", Journal of Computer and System Sciences 52(3) (1996), pp. 495–505, [doi:10.1006/jcss.1996.0037](https://doi.org/10.1006/jcss.1996.0037) (the conservative extension theorem for the nested relational calculus, proved through its normal-form rewriting).
