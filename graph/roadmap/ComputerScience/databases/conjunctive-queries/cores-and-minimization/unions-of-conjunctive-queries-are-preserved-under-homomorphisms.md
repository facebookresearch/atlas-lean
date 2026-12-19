# Unions of conjunctive queries are preserved under homomorphisms

Let $q$ be a union of conjunctive queries in which the disjuncts may also contain equality atoms $y = a$ between a
variable and a constant, and let $C$ be a finite set containing every constant occurring in $q$. An answer of $q$ on a
database is an [answer](../answers-of-a-conjunctive-query.md) of one of its disjuncts. For databases $D, D'$ and tuples
$\bar a, \bar b$ of equal length with entries in $\mathrm{Dom}(D)$ and $\mathrm{Dom}(D')$, write
$(D, \bar a) \to_C (D', \bar b)$, as for [conjunctive queries](../conjunctive-queries-are-preserved-under-homomorphisms.md),
when some map $h : \mathrm{Dom}(D) \to \mathrm{Dom}(D')$ that is the identity on $C \cap \mathrm{Dom}(D)$ sends every fact
of $D$ to a fact of $D'$ and satisfies $h(\bar a) = \bar b$. Then $q$ is preserved under homomorphisms:

$$(D, \bar a) \to_C (D', \bar b) \text{ and } \bar a \in q(D) \implies \bar b \in q(D').$$

An equality atom $y = a$ is expressed by writing $a$ for $y$ throughout its disjunct, head included, so the disjuncts are
conjunctive queries whose head and body terms may be constants; they need not have the same arity.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Proposition 28.10 and the discussion of Theorem 28.11 (pp. 257–258).
- B. Rossman, "Homomorphism preservation theorems", *Journal of the ACM* 55(3), Article 15, 2008, Theorem 1.7 (p. 3) and §2.1 (structures with nonempty universe).
