# Inverting declaration and dependent-function subtyping in D<:

Let $\Gamma$ be a well-formed invertible $D_{<:}$ context. For declarations and dependent function types closed in $\Gamma$, the following two implications hold.

- If $\Gamma\vdash\{A:S_1..U_1\}<:\{A:S_2..U_2\}$, then $\Gamma\vdash S_2<:S_1$ and $\Gamma\vdash U_1<:U_2$.
- If $\Gamma\vdash\forall(x:S_1)\,U_1<:\forall(x:S_2)\,U_2$, then $\Gamma\vdash S_2<:S_1$ and $\Gamma;x:S_2\vdash U_1<:U_2$. Here the binders are renamed to the same fresh $x$; no invertibility hypothesis is imposed on the extended context.

## Depends on

- [The calculus D<:](../the-calculus-d-sub.md)
- [Invertible contexts](invertible-contexts.md)

## Proof depends on

- [Shapes of supertypes in invertible contexts](supertype-shapes.md)
- [Shapes of subtypes in invertible contexts](subtype-shapes.md)

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §4.4, Lemma 9, p. 9:8.
