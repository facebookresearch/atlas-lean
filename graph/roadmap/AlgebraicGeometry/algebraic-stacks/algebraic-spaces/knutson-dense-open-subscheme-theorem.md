# Knutson's dense open subscheme theorem for locally quasi-separated algebraic spaces

Every Zariski-locally quasi-separated (in particular every quasi-separated) algebraic space $X$ over a scheme $S$ contains a dense open subspace $X' \subset X$ that is a scheme and contains every point of codimension $0$ of $X$.

Let $S$ be a scheme and let $X$ be an algebraic space over $S$. Recall that $X$ is **quasi-separated** if its diagonal $\Delta_{X/S} \colon X \to X \times_S X$ is quasi-compact, and **Zariski-locally quasi-separated** if $X$ admits a Zariski open covering by quasi-separated open subspaces.

**Theorem (Knutson).** If $X$ is a Zariski-locally quasi-separated algebraic space over $S$, then there exists a dense open subspace $X' \subset X$ which is representable by a scheme. More precisely, $X'$ can be chosen to contain every point $x \in |X|$ of codimension $0$ (every generic point of an irreducible component of $X$).

In addition, the underlying topological space $|X|$ of any Zariski-locally quasi-separated algebraic space is sober (`Tag 06NJ`), and if $X$ is quasi-compact and quasi-separated then $|X|$ is a spectral space (`Tag 0A4G`). The proof reduces to a quasi-compact separated étale presentation $U \to X$ with $U$ affine, passes to the maximal $R$-invariant open $W \subset U$ over which $s \colon R \to U$ is finite, and constructs the scheme quotient $W/R$ via finite locally free descent.

## Depends on

- [Étale equivalence relation presentation of an algebraic space](etale-equivalence-relation-presentation-of-an-algebraic-space.md)
- [Quotient of an étale equivalence relation is an algebraic space](quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)
- [Effective fpqc descent for affine morphisms](../flat-descent/effective-fpqc-descent-for-affine-morphisms.md)

## Proof depends on

- [Étale equivalence relation presentation of an algebraic space](etale-equivalence-relation-presentation-of-an-algebraic-space.md)
- [Effective fpqc descent for affine morphisms](../flat-descent/effective-fpqc-descent-for-affine-morphisms.md)
- [Effective of finite Etale](../../schemes-and-morphisms/flat-morphisms-and-descent/descent-action/effective-of-finite-etale.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Proposition ([Tag 06NH](https://stacks.math.columbia.edu/tag/06NH)), Lemma ([Tag 06NJ](https://stacks.math.columbia.edu/tag/06NJ)), and Lemma ([Tag 0A4G](https://stacks.math.columbia.edu/tag/0A4G)).
- D. Knutson, [*Algebraic Spaces*](https://doi.org/10.1007/BFb0059750), Lecture Notes in Math. 203, Springer, 1971, Ch. II, Theorem 6.6.
