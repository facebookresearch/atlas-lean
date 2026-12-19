# Urzyczyn: type reconstruction in F-omega is undecidable

Erasing the type information of a higher-order polymorphic program destroys decidability: deciding whether an untyped term is the erasure of an F-omega term has no algorithm.

**Theorem (Urzyczyn, 1997).** Let System F-omega be the higher-order polymorphic lambda calculus with type operators of all finite kinds, and let $\mathrm{erase}(M)$ be the untyped term obtained from a well-typed F-omega term $M$ by deleting all type abstractions, type applications and type annotations. The problem of deciding, for an untyped lambda term $N$, whether there is a well-typed F-omega term $M$ with $\mathrm{erase}(M) = N$, is undecidable. The undecidability already holds for the fragment in which quantification is restricted to variables of kinds built from the base kind by at most one arrow.

## Expansion

A formalization needs the kinding and typing rules of F-omega, the erasure map, and the reduction from an undecidable problem. The reduction encodes computations so that the type reconstruction search must solve a semi-unification-like problem at higher kinds; the key technical step is a generation lemma for the kinded system that constrains which type operators can appear in a reconstruction.

The statement should be careful to quantify over all well-typed terms with the given erasure rather than over a fixed typing derivation, and to record the kind restriction under which the result already holds.

Key unstated prerequisites needed before this node is ready for formalization:

- The kinding and typing judgements of F-omega together with the erasure map.
- A generation lemma for F-omega typing constraining the shape of reconstructions.
- The encoding of an undecidable problem (semi-unification or a machine halting problem) in higher-kinded type reconstruction.

## Depends on

- [Typability and type checking in System F are undecidable](../system-f/curry-style-system-f/typability-and-type-checking-in-system-f-are.md)

## Proof depends on

- [Typability and type checking in System F are undecidable](../system-f/curry-style-system-f/typability-and-type-checking-in-system-f-are.md)
- [Strong normalization of F-omega](../normalization-and-logical-relations/strong-normalization-of-f-omega.md)
- [Semi-unification is undecidable](../system-f/curry-style-system-f/semi-unification-is-undecidable.md)

## Sources

- P. Urzyczyn, Type reconstruction in F-omega, Mathematical Structures in Computer Science 7(4) (1997), 329–358, [https://doi.org/10.1017/s0960129597002302](https://doi.org/10.1017/s0960129597002302) (main theorem).
