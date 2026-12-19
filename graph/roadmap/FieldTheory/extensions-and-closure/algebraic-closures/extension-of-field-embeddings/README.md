# Extension of field embeddings

Let $E/F$ and $K/F$ be field extensions. Suppose that every $x\in E$ is integral over $F$ and that its minimal polynomial over $F$ splits in $K[X]$ after mapping the coefficients into $K$. Let $L$ be any intermediate field of $E/F$. Every $F$-algebra embedding $f:L\to K$ extends to an $F$-algebra embedding $\varphi:E\to K$: for every $y\in L$, $\varphi(y)=f(y)$. No finiteness or separability hypothesis is required.

## Idea

A lift can start on the base field. To extend it across a new algebraic element, one must choose an image that respects the polynomial relations already fixed by the map on the smaller domain.

## Statements

- [Extending an intermediate-field embedding when minimal polynomials split](extending-an-intermediate-field-embedding-when-m.md) — `IntermediateField.exists_algHom_of_splits`.

## In Mathlib

- [Partial embeddings with an intermediate domain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Extension.lean#L34 "IntermediateField.Lifts") — the proof records the field reached so far together with the embedding already defined on it, so a larger domain can extend the same map.
