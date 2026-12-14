# Amarilli-Benedikt: finite open-world query answering under FDs and unary inclusion dependencies

For functional dependencies and unary inclusion dependencies, finite open-world query answering reduces to unrestricted query answering after closing the dependencies under finite implication, which makes it decidable on arbitrary-arity signatures.

**Theorem (Amarilli and Benedikt, 2020).** Let $\Sigma$ be a finite set of functional dependencies and unary inclusion dependencies $R[A] \subseteq S[B]$ over a relational signature of arbitrary arity, and let $\Sigma^*$ be the closure of $\Sigma$ under finite implication, the set of functional and unary inclusion dependencies that hold in every finite instance satisfying $\Sigma$. Let $I$ be a finite instance over constants and $q$ a Boolean union of conjunctive queries without constants.

1. If $I$ violates a functional dependency of $\Sigma$, then no instance $J \supseteq I$ satisfies $\Sigma$, and $q$ is entailed vacuously both in the finite and in the unrestricted sense.
2. Otherwise the following are equivalent: (a) every finite instance $J \supseteq I$ satisfying $\Sigma$ satisfies $q$; (b) every (finite or infinite) instance $J \supseteq I$ satisfying $\Sigma^*$ satisfies $q$.

In particular, since $\Sigma^*$ is computable and unrestricted query answering under functional and unary inclusion dependencies is decidable, finite open-world query answering for functional and unary inclusion dependencies is decidable.

## Expansion

Item 1 holds because two tuples of $I$ violating a functional dependency with distinct constants remain in every superinstance. The closure $\Sigma^*$ is computable by the cycle rule of Cosmadakis, Kanellakis and Vardi, which reverses unary inclusions and functional dependencies along cycles. In item 2, (b) implies (a) because every finite instance satisfying $\Sigma$ satisfies $\Sigma^*$. For the converse, the paper builds, for $I$ satisfying the functional dependencies and every bound $k$, a finite instance $J \supseteq I$ satisfying $\Sigma$ that is $k$-universal for $\Sigma^*$: every Boolean union of conjunctive queries with at most $k$ atoms true in $J$ is entailed by $I$ and $\Sigma^*$ in the unrestricted sense. Taking $k = \lvert q \rvert$, if (b) fails then $q$ is not entailed by $I$ and $\Sigma^*$, so it fails in $J$, and (a) fails. The construction completes $I$ by a finite chase that respects the functional dependencies and uses combinatorial gadgets to close the cycles of unary inclusions forced by $\Sigma^*$ without creating small query matches; it is effective, which is what makes the reduction usable.

Key unstated prerequisites needed before this node is ready for formalization:

- Finite and unrestricted implication of functional and unary inclusion dependencies and the finite closure operation.
- The unrestricted chase under functional and unary inclusion dependencies.
- Construction of finite $k$-universal models respecting functional dependencies.

## Depends on

- [Finite and unrestricted implication coincide for functional dependencies and for inclusion dependencies](../finite-and-unrestricted-implication-coincide-for-pure-dependencies.md)
- [Open-world semantics and certain answers with nulls](../../bags-and-nulls/open-world-semantics-and-certain-answers-with-nulls.md)

## Proof depends on

- [Finite and unrestricted implication coincide for functional dependencies and for inclusion dependencies](../finite-and-unrestricted-implication-coincide-for-pure-dependencies.md)
- [Open-world semantics and certain answers with nulls](../../bags-and-nulls/open-world-semantics-and-certain-answers-with-nulls.md)

## Sources

- A. Amarilli and M. Benedikt, "Finite open-world query answering with number restrictions", ACM Transactions on Computational Logic 21(4) (2020), Article 27, [doi:10.1145/3365834](https://doi.org/10.1145/3365834) (the main theorem for functional and unary inclusion dependencies: finite open-world query answering reduces to unrestricted query answering under the finite closure, via finite k-universal instances, as stated in the introduction and proved in the body of the paper).
