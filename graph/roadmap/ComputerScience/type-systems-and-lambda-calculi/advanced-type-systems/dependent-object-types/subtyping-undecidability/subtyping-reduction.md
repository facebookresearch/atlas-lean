# Subtyping is preserved and reflected on the arrow-free translation

Let $\Gamma$ be a well-formed context of $F_{<:}^{-}$ and let $S,U$ be arrow-free types whose free variables are bound in $\Gamma$. Write $E$ for the type translation and $C$ for the context translation into $D_{<:}$. The map on decision instances sends $(\Gamma,S,U)$ to $(C(\Gamma),E(S),E(U))$. It is computable and preserves both yes- and no-instances: with original $D_{<:}$ subtyping on the right,

$$
\Gamma\vdash_{F_{<:}^{-}} S<:U
\quad\Longleftrightarrow\quad
C(\Gamma)\vdash_{D_{<:}} E(S)<:E(U).
$$

The equivalence concerns translated judgments, not arbitrary $D_{<:}$ types or contexts.

## Depends on

- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Translation of arrow-free types and contexts](arrow-free-translation.md)
- [The calculus D<:](../the-calculus-d-sub.md)

## Proof depends on

- [Equivalence of original and normal-form subtyping](normal-form-equivalence.md)
- [Translated contexts are invertible](translated-contexts-are-invertible.md)
- [Inversion for declarations and dependent functions](subtyping-inversion.md)
- [Shapes of subtypes in invertible contexts](subtype-shapes.md)

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, §4.2, Theorem 3 (preservation, after Amin et al.); §4.6, Theorem 12 (reflection) and the proof of Theorem 13 (the two directions on the arrow-free fragment), pp. 9:7, 9:12–13.
