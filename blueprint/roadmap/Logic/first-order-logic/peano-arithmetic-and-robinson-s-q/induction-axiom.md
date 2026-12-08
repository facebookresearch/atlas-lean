# Induction axiom

For a formula $\varphi(x, \vec y)$ of the language of arithmetic with one induction variable $x$ and $k$
parameters $\vec y = (y_1, \dots, y_k)$, the induction axiom is the sentence

$$
\forall \vec y \, [\varphi(0, \vec y) \to (\forall x \, (\varphi(x, \vec y) \to \varphi(S x, \vec y))) \to \forall x \, \varphi(x, \vec y)].
$$

The body is built with the parameters free, substituting for and quantifying the induction variable,
and the parameters are then universally closed. For $k = 0$ this is the parameter-free induction axiom.

## Remarks

The two outer implications associate to the right. Enderton puts the base and step together as a conjunction in the antecedent. These forms are logically equivalent; they are not the same formula tree. A [separate induction instance](../presburger-arithmetic/decidability-of-presburger-arithmetic/induction-axiom.md) uses the ordered additive signature without multiplication.

## Sources

- [`Cslib.Logic.FOL.Arithmetic.inductionAxiom`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/CSLibExt/Logics/FirstOrder/Arithmetic.lean#L187-L192), the formal definition.
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (2001), §3.7, pp. 269–270, the universal closures of the induction formulas for Peano arithmetic.
