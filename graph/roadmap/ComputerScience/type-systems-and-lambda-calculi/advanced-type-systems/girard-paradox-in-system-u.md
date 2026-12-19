# Girard's paradox: System U is inconsistent

Impredicative quantification over a universe that contains itself is inconsistent: in System U every type is inhabited and normalization fails.

**Theorem (Girard, 1972; Hurkens, 1995).** Let System U be the pure type system with sorts $\ast$, $\square$ and $\triangle$, axioms $\ast : \square$ and $\square : \triangle$, and rules $(\ast, \ast)$, $(\square, \ast)$, $(\square, \square)$, $(\triangle, \ast)$ and $(\triangle, \square)$, and let System U-minus be obtained by omitting the rule $(\triangle, \ast)$. Then both systems are logically inconsistent: there is a closed term $M$ with $\vdash M : \bot$ where $\bot = \Pi \alpha : \ast.\, \alpha$, hence every type is inhabited. Consequently neither system is normalizing, since a normalizing pure type system with these sorts would have no closed inhabitant of $\bot$.

## Expansion

A formalization follows Hurkens' construction, which is short enough to be checked directly: one defines the type of paradoxical universes, a power-set-like operator, and from a putative universe builds an element that both does and does not belong to a well-foundedness predicate, yielding an inhabitant of $\bot$. The construction is purely syntactic, so the formal content is the typing derivation.

A second part of the statement is the failure of normalization: since the inhabitant of $\bot$ can be applied to $\bot$ itself, one obtains a term whose reduction does not terminate, which is proved by exhibiting the loop explicitly.

Key unstated prerequisites needed before this node is ready for formalization:

- The pure type system presentation of System U and U-minus with their sorts, axioms and rules.
- Hurkens' paradoxical term, with its full typing derivation.
- The argument from inhabitation of the empty type to the failure of (weak) normalization.

## Depends on

- [Pure type systems and the calculus of constructions](pure-type-systems-and-the-calculus-of.md)

## Proof depends on

- [Pure type systems and the calculus of constructions](pure-type-systems-and-the-calculus-of.md)
- [Consistency of the calculus of constructions from normalization](../calculus-of-constructions/consistency-of-the-calculus-of-constructions.md)
- [Strong normalization of CCω](../calculus-of-constructions/strong-normalization.md)

## Sources

- A. J. C. Hurkens, "A simplification of Girard's paradox", Typed Lambda Calculi and Applications (TLCA 1995), Lecture Notes in Computer Science 902, Springer, 1995, 266–278, [https://doi.org/10.1007/BFb0014058](https://doi.org/10.1007/BFb0014058) (main theorem — a looping combinator inhabiting the empty type of System U-minus).
