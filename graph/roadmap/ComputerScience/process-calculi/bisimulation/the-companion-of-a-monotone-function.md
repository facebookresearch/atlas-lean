# Pous: the companion and up-to techniques

Enhanced coinduction has a canonical justification: every monotone function on a complete lattice has a largest compatible function, and it subsumes all valid up-to techniques.

**Theorem (Pous, 2016).** Let $L$ be a complete lattice and $b : L \to L$ monotone. Call $f : L \to L$ compatible with $b$ when $f$ is monotone and $f \circ b \le b \circ f$ pointwise. Then the pointwise supremum $t$ of all functions compatible with $b$, called the companion of $b$, is itself monotone and compatible, is idempotent ($t \circ t = t$), is above the identity and above $b$, and satisfies $t(\bot)$ equal to the greatest fixed point $\nu b$. Consequently the enhanced coinduction principle is sound: if $x \le b(t(x))$ then $x \le \nu b$; and compatible functions compose, so up-to techniques can be combined modularly.

## Expansion

A formalization needs complete lattices, monotone functions, compatibility, and the definition of the companion as a supremum over the (possibly proper) class of compatible functions, which must be handled by taking a suitable set-indexed family or by an explicit construction.

The proofs are short lattice-theoretic arguments: compatibility of the supremum, idempotence from compatibility of the composite, and the enhanced principle from the fact that $t(x)$ is a $b$-invariant whenever $x \le b(t(x))$.

Key unstated prerequisites needed before this node is ready for formalization:

- Complete lattices with monotone functions and the greatest fixed point via the Knaster–Tarski theorem.
- Compatibility of a function with respect to a monotone map, and closure of compatibility under composition and suprema.
- A set-theoretically sound construction of the companion as a supremum of compatible functions.

## Depends on

- [Coalgebra of a set endofunctor and behavioural equivalence](../../../Logic/modal-logic/bisimulation/coalgebraic-semantics/coalgebra-of-a-set-endofunctor.md)

## Proof depends on

- [Strong bisimilarity implies weak bisimilarity](to-hom-weak-bisimilarity.md)
- [Coalgebra of a set endofunctor and behavioural equivalence](../../../Logic/modal-logic/bisimulation/coalgebraic-semantics/coalgebra-of-a-set-endofunctor.md)
- [Abstract GSOS: universal semantics and bisimilarity as a congruence](../../../Logic/modal-logic/bisimulation/coalgebraic-semantics/abstract-gsos-bisimilarity-is-a-congruence.md)

## Sources

- D. Pous, Coinduction all the way up, Proceedings of the 31st ACM/IEEE Symposium on Logic in Computer Science (2016), 307–316, [https://doi.org/10.1145/2933575.2934564](https://doi.org/10.1145/2933575.2934564) (main theorems).
