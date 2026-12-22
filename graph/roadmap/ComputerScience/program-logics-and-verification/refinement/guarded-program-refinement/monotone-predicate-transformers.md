# Monotone predicate transformers

For a set of states $\Sigma$, identify predicates with subsets of $\Sigma$, ordered by inclusion.
A *monotone predicate transformer* is a map $S : 2^\Sigma \to 2^\Sigma$ such that
$Q \subseteq R$ implies $S(Q) \subseteq S(R)$ for all predicates $Q,R$.

The *refinement order* compares two such maps pointwise: $S \sqsubseteq T$ means that
$S(R) \subseteq T(R)$ for every $R \subseteq \Sigma$. For predicates $P,Q\subseteq\Sigma$, the total-correctness triple
$[P]\,S\,[Q]$ holds when $P \subseteq S(Q)$.

Call $S$ *strict* if $S(\varnothing)=\varnothing$, and *miraculous* otherwise.
Strictness is not part of the definition of a monotone predicate transformer.

## Depends on

- [Partially ordered set](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Sources

- V. Preoteasa, [*Algebra of Monotonic Boolean Transformers*](https://isa-afp.org/release/afp-MonoBoolTranAlgebra-2026-10-26.tar.gz), *Archive of Formal Proofs*, 2011, release of 26 October 2026. For the powerset instance: `Mono_Bool_Tran.thy`, `MonoTran` and `less_eq_MonoTran` (lines 126–147); `Statements.thy`, `wp`, `Assertion_wp` and `hoare` (lines 59–60 and 131–136) for the triple.
- C. Morgan, [*Programming from Specifications*](https://www.cs.ox.ac.uk/publications/books/PfS/), second edition, 1998 web text, §23.2, p. 250 (total correctness), Definition 23.3, p. 252 (refinement), and Definition 23.6, p. 254 (the strictness condition, called feasibility, and miracles).
