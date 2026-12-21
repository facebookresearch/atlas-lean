# Zariski's main theorem for algebraic spaces

Every quasi-finite separated morphism $f \colon X \to Y$ from an algebraic space $X$ to a quasi-compact quasi-separated algebraic space $Y$ factors as a quasi-compact open immersion $X \hookrightarrow T$ followed by a finite morphism $T \to Y$.

Let $S$ be a scheme and let $f \colon X \to Y$ be a morphism of algebraic spaces over $S$.

**Theorem (Zariski's Main Theorem for algebraic spaces).** Assume that $f \colon X \to Y$ is quasi-finite and separated and that $Y$ is quasi-compact and quasi-separated. Then there exists an algebraic space $T$ over $S$ and a factorization

$$X \xrightarrow{\;j\;} T \xrightarrow{\;\pi\;} Y$$

of $f = \pi \circ j$ such that $j \colon X \to T$ is a quasi-compact open immersion and $\pi \colon T \to Y$ is a finite morphism (`Tag 082K`). If in addition $f$ is locally of finite presentation, then $T$ may be chosen so that $\pi \colon T \to Y$ is finite and of finite presentation (`Tag 0874`).

**Corollary (Characterization of finite morphisms of algebraic spaces).** A morphism $f \colon X \to Y$ of algebraic spaces over $S$ is finite if and only if it is proper and locally quasi-finite, equivalently proper with discrete fibers $|X_k|$ over every field point $\mathrm{Spec}(k) \to Y$ (`Tag 0A4X`).

## Depends on

- [Separated locally quasi-finite morphisms of algebraic spaces are representable](separated-locally-quasi-finite-morphisms-are-representable.md)
- [Finite morphisms are the proper locally quasi-finite morphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md)
- [Closed immersions are the proper monomorphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/closed-immersion-iff-proper-and-mono.md)

## Proof depends on

- [Separated locally quasi-finite morphisms of algebraic spaces are representable](separated-locally-quasi-finite-morphisms-are-representable.md)
- [Finite morphisms are the proper locally quasi-finite morphisms](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md)
- [Effective fpqc descent for quasi-affine morphisms](../flat-descent/effective-fpqc-descent-for-quasi-affine-morphisms.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 082K](https://stacks.math.columbia.edu/tag/082K)), Lemma ([Tag 0874](https://stacks.math.columbia.edu/tag/0874)), and Lemma ([Tag 0A4X](https://stacks.math.columbia.edu/tag/0A4X)).
- D. Knutson, [*Algebraic Spaces*](https://doi.org/10.1007/BFb0059750), Lecture Notes in Math. 203, Springer, 1971, Ch. II, Theorem 6.15.
