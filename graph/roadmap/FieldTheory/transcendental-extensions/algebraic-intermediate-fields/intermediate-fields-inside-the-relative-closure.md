# Intermediate fields inside the relative algebraic closure

Let $L/E$ be any field extension. Write $E_0$ for the subfield of $L$ consisting of elements algebraic over $E$ and $i:E_0\hookrightarrow L$ for inclusion. The map $H\mapsto i(H)$ is an order isomorphism, for inclusion, from the intermediate fields of $E_0/E$ to the intermediate fields $F$ of $L/E$ algebraic over $E$. Its inverse sends $F$ to $i^{-1}(F)$.

In particular the correspondence distinguishes distinct subfields of $L$ even when they are isomorphic as abstract extensions of $E$. No finiteness or separability hypothesis is needed.

## Depends on

- [Subfields containing the image of the base field](../../extensions-and-closure/intermediate-fields-and-adjunction/intermediate-fields-of-an-extension/subfields-containing-the-image-of-the-base-field.md)
- [The intermediate field underlying the integral closure](../../extensions-and-closure/relative-algebraic-closure/relative-closure.md)
- [Algebraic extension of fields](../../extensions-and-closure/algebraic-extensions-and-degree/algebraic-extension.md)

## Proof depends on

- [The elements algebraic over a subfield form a subfield](../../extensions-and-closure/algebraic-extensions-and-degree/algebraic-elements-form-a-subfield.md)

## Expansion

Use `IntermediateField.lift` along the inclusion and `le_algebraicClosure_iff` to identify its image. Check the two composites on the underlying sets.

## Sources

Derived here. For the application see Jaime Gutierrez and David Sevilla, *Computation of unirational fields*, arXiv:0804.1679v1, Theorem 3, p. 3.
