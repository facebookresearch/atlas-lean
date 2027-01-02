# Linearly used continuations and linear CPS

The continuation-passing style (CPS) translation of pure functional calculi (and of control effects such as exceptions and coroutines that invoke each continuation at most once) factors through a *linearly typed* target calculus in which every continuation variable is used linearly. On the simply typed $\lambda$-calculus without recursion and effects this embedding is full and faithful on translated judgements.

In standard CPS, a function $A \to B$ translates to $A^* \to (B^* \to R) \to R$, allowing target terms that ignore or invoke the continuation $k : B^* \to R$ multiple times (corresponding to unrestricted `call/cc` and breaking full abstraction). Making the *use of the continuation* linear, while the value passed to the continuation stays unrestricted, yields the linear CPS translation

$$(A \to B)^{\circ} = {!}(A^{\circ}) \multimap ({!}(B^{\circ}) \multimap R) \multimap R,$$

where the answer type $R$ is kept linear and the continuation $k : {!}(B^{\circ}) \multimap R$ must occur exactly once in every branch of a term (or, with an additive product $({!}(B^{\circ}) \multimap R) \& ({!}(E^{\circ}) \multimap R)$, the pair of the normal and the exception continuation is used linearly in every branch: a projection selects one of the two, not both, but a term can also pass the pair on whole, without a choice of its own). The exponential on $B^{\circ}$ is needed for composition: in $g\,(f\,x)$ the continuation of $f$ passes the value it receives to $g$, which takes a value of type ${!}(B^{\circ})$. Linear use of $k$ is a condition on typed terms, not on their evaluation: in an extension with recursion, a computation that diverges never calls its continuation. For the simply typed call-by-value $\lambda$-calculus, with $R$ a base type for which there are no constants, this linear CPS transformation is sound, preserves and reflects provable equality, and is *full* on translated judgements: every target term of type $({!}(A^{\circ}) \multimap R) \multimap R$ whose free variables have the types of translated source variables is provably equal to the translation of a source term. Fullness is not claimed for other target types. Whether the translation is also full for extensions with exceptions or state is left open here.

## Depends on

- [Cbn correct](../../../programming-language-semantics/compilers-parsing-translation-and-code-generation/continuation-passing-style-translation/cbn-correct.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Proof depends on

- [Cbn correct](../../../programming-language-semantics/compilers-parsing-translation-and-code-generation/continuation-passing-style-translation/cbn-correct.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Sources

- M. Hasegawa, "Linearly Used Effects: Monadic and CPS Transformations into the Linear Lambda Calculus", *Proceedings of FLOPS 2002*, LNCS 2441, Springer, 2002, pp. 167–182, [DOI 10.1007/3-540-45788-7_10](https://doi.org/10.1007/3-540-45788-7_10), Section 4, Theorem 4.1.
- H. Thielecke, *Categorical Structure of Continuation Passing Style*, PhD thesis, University of Edinburgh, 1997, [Edinburgh Research Archive](https://era.ed.ac.uk/handle/1842/14998), Chapters 3–5.
