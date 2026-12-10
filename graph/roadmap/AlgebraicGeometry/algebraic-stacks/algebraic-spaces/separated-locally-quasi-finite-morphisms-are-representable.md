# Separated locally quasi-finite morphisms of algebraic spaces are representable

Every morphism of algebraic spaces $f \colon X \to Y$ that is separated and locally quasi-finite is representable by schemes; in particular, an algebraic space that is separated and locally quasi-finite over a scheme is itself a scheme.

Let $S$ be a scheme and let $f \colon X \to Y$ be a morphism of algebraic spaces over $S$. Recall that $f$ is **separated** if its diagonal $\Delta_{X/Y} \colon X \to X \times_Y X$ is a closed immersion, and **locally quasi-finite** if for étale presentations $U \to X$ and $V \to Y$ with a lift $h \colon U \to V$, the scheme morphism $h$ is locally quasi-finite.

**Theorem (Knutson–Raynaud).**

1. If $T$ is a scheme over $S$ and $f \colon X \to T$ is a separated and locally quasi-finite morphism from an algebraic space $X$ to $T$, then $X$ is representable by a scheme (`Tag 03XX`).
2. More generally, if $f \colon X \to Y$ is a separated and locally quasi-finite morphism of algebraic spaces over $S$, then $f$ is representable by schemes (`Tag 0418`).

In particular, every monomorphism of algebraic spaces that is locally of finite type is separated and locally quasi-finite (`Tag 0463`) and hence representable by schemes.

## Depends on

- [Knutson's dense open subscheme theorem for locally quasi-separated algebraic spaces](knutson-dense-open-subscheme-theorem.md)
- [Effective fpqc descent for quasi-affine morphisms](../flat-descent/effective-fpqc-descent-for-quasi-affine-morphisms.md)

## Proof depends on

- [Knutson's dense open subscheme theorem for locally quasi-separated algebraic spaces](knutson-dense-open-subscheme-theorem.md)
- [Effective fpqc descent for quasi-affine morphisms](../flat-descent/effective-fpqc-descent-for-quasi-affine-morphisms.md)
- [Étale equivalence relation presentation of an algebraic space](etale-equivalence-relation-presentation-of-an-algebraic-space.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Proposition ([Tag 03XX](https://stacks.math.columbia.edu/tag/03XX)), Lemma ([Tag 0418](https://stacks.math.columbia.edu/tag/0418)), and Lemma ([Tag 0463](https://stacks.math.columbia.edu/tag/0463)).
- D. Knutson, [*Algebraic Spaces*](https://doi.org/10.1007/BFb0059750), Lecture Notes in Math. 203, Springer, 1971, Ch. II, Corollary 6.17.
