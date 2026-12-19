# Bancilhon-Paredaens: relational algebra is BP-complete

On a single finite database instance, the relations definable by a relational algebra expression (equivalently, a relational calculus formula) without constants are exactly the relations over the active domain that every automorphism of the instance maps onto themselves.

**Theorem (Bancilhon, 1978; Paredaens, 1978).** Let $\mathbf{R} = (R_1, \dots, R_m)$ be a relational schema with $m \ge 1$ in which some $R_j$ has positive arity, let $I$ be a finite instance over $\mathbf R$, let $\mathrm{adom}(I)$ be the finite set of values occurring in $I$, and let $k \ge 1$. An *automorphism* of $I$ is a bijection $\pi : \mathrm{adom}(I) \to \mathrm{adom}(I)$ with $\pi(R_j^I) = R_j^I$ for every $j$, acting on tuples coordinatewise. For every relation $T \subseteq \mathrm{adom}(I)^k$ the following are equivalent:

1. there is a relational algebra expression $E$ over $\mathbf{R}$ using selection with equality between attributes, projection, Cartesian product, union, difference and renaming, and no constants, such that $E(I) = T$;
2. $\pi(T) = T$ for every automorphism $\pi$ of $I$.

This is definability on the single instance $I$: the expression $E$ depends on $I$, and is not claimed to define $T$ uniformly on other instances. By Codd's theorem, condition 1 may equivalently ask for a safe-range relational calculus query without constants.

## Expansion

The implication from 1 to 2 is genericity: by induction on $E$, $E(\pi(J)) = \pi(E(J))$ for every instance $J$ and every bijection $\pi$ of the domain, and $\pi(I) = I$ for an automorphism. For the converse, first, the empty relation of arity $k$ is defined by $E_\emptyset$, built from $R_j - R_j$ for some $R_j$ of positive arity $a$ by Cartesian products and a projection to $k$ attributes; this handles $T = \emptyset$ and the case $\mathrm{adom}(I) = \emptyset$. Otherwise enumerate $\mathrm{adom}(I) = \{a_1, \dots, a_n\}$, let $\mathrm{Adom}(y)$ be the formula stating that $y$ occurs in some position of some relation, and let $\delta(x_1, \dots, x_n)$ be the conjunction of $\bigwedge_i \mathrm{Adom}(x_i)$, of all atoms $R_j(\bar x)$ true of the corresponding $a$'s and the negations of the false ones, of $x_i \ne x_{i'}$ for $i \ne i'$, and of $\forall y\, (\mathrm{Adom}(y) \to \bigvee_i y = x_i)$, all quantifiers being relativized to $\mathrm{Adom}$. The tuples satisfying $\delta$ in $I$ are exactly the images of $(a_1, \dots, a_n)$ under automorphisms, so a nonempty $T$, a finite union of automorphism orbits, is the union over $t \in T$ of the projections of $\delta$ onto coordinates naming $t$. The formula is safe-range and is translated into the algebra by Codd's theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- The genericity lemma: relational algebra commutes with every bijection of the underlying domain.
- The diagram formula of a finite instance and the fact that its solutions are exactly the automorphic images of the enumeration of the active domain.

## Depends on

- [Codd's theorem: safe-range calculus equals relational algebra](../../relational-calculus/codd-s-theorem-safe-range-calculus-equals-relational-algebra.md)
- [Relational algebra queries](../../relational-algebra/expr.md)

## Proof depends on

- [Codd's theorem: safe-range calculus equals relational algebra](../../relational-calculus/codd-s-theorem-safe-range-calculus-equals-relational-algebra.md)
- [Relational algebra queries](../../relational-algebra/expr.md)

## Sources

- F. Bancilhon, "On the completeness of query languages for relational data bases", Mathematical Foundations of Computer Science 1978, Lecture Notes in Computer Science 64, Springer, 1978, pp. 112–123, [doi:10.1007/3-540-08921-7_60](https://doi.org/10.1007/3-540-08921-7_60) (main theorem on completeness of the relational calculus).
- J. Paredaens, "On the expressive power of the relational algebra", Information Processing Letters 7(2) (1978), pp. 107–111, [doi:10.1016/0020-0190(78)90055-8](https://doi.org/10.1016/0020-0190%2878%2990055-8) (main theorem).
