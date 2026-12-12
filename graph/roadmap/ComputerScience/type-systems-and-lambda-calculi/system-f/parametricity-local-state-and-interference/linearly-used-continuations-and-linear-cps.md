# Linearly used continuations and linear CPS

The continuation-passing style (CPS) translation of pure functional calculi (and of control effects such as exceptions and coroutines that invoke each continuation at most once) factors through a *linearly typed* target calculus in which every continuation variable is used linearly, yielding a full and faithful embedding.

In standard CPS, a function $A \to B$ translates to $A^* \to (B^* \to R) \to R$, allowing target terms that ignore or invoke the continuation $k : B^* \to R$ multiple times (corresponding to unrestricted `call/cc` and breaking full abstraction). Replacing the continuation arrow by a *linear* implication yields the linear CPS translation

$$(A \to B)^{\circ} = !(A^{\circ}) \to (B^{\circ} \multimap R) \multimap R,$$

where the answer type $R$ is kept linear and the continuation $k : B^{\circ} \multimap R$ must be called exactly once (or, with additive sums $(B^{\circ} \multimap R) \& (E^{\circ} \multimap R)$, exactly one of the normal or exception continuation is invoked). For simply typed $\lambda$-calculi (and extensions with exceptions or state), this linear CPS transformation is sound, preserves $\beta\eta$-equivalence, and is *full*: every well-typed linear CPS target term is $\beta\eta$-equivalent to the translation of a source term.

## Depends on

- [Cbn correct](../../../programming-language-semantics/continuation-passing-style-translation/cbn-correct.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Proof depends on

- [Cbn correct](../../../programming-language-semantics/continuation-passing-style-translation/cbn-correct.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Sources

- M. Hasegawa, "Linearly Used Effects: Monadic and CPS Transformations into the Linear Lambda Calculus", *Proceedings of FLOPS 2002*, LNCS 2441, Springer, 2002, pp. 167–182, [DOI 10.1007/3-540-45788-7_10](https://doi.org/10.1007/3-540-45788-7_10), Section 4, Theorem 4.1.
- H. Thielecke, *Categorical Structure of Continuation Passing Style*, PhD thesis, University of Edinburgh, 1997, [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/14998), Chapters 3–5.
