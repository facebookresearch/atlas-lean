# Uniform bounds for section generators

Let $X$ be a nonempty projective variety over an algebraically closed valued field $K$, and $L$ an ample line bundle with a metric bounded in the projective convention. Every global section of every positive power $L^n$ has finite sup norm. For any finite family $s_1,\ldots,s_m$ of global sections spanning $L^n$ at every point, there is $c_n>0$ such that

$$\max_j\|s_j(x)\|\ge c_n\qquad (x\in X(K)).$$

In particular the boundedness condition is independent of the chosen embedding by a power. For each such $n$, $Q_{n,x}$ is a norm and there is $B_n<\infty$ independent of $x$ with

$$\|w\|\le Q_{n,x}(w)\le B_n\|w\|\qquad(w\in L_x^n).$$

## Depends on

- [Bounded metrics and quotients of evaluation](bounded-metrics-and-quotients-of-evaluation.md)
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Standard affine open cover of projective space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/the-structure-morphism-of-projective-space-over/affine-open-cover.md). On a closed subvariety of a chart, regular functions are represented by polynomials in the affine coordinates.
- [Hilbert's Nullstellensatz](../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md), applied to the equations of an affine chart and the functions with no common zero there.

## Expansion

Check the comparison for the valued fields of the source without assuming compactness of $X(K)$. Where $\|t_i(x)\|$ is maximal, all coordinates $t_l/t_i$ have absolute value at most one. Bound the regular functions $s_j^a/t_i^n$ there by their polynomial representatives. A linear combination with regular coefficients equals one, giving the reverse estimate. For the quotient, scale a section with maximal value at the point to lift the prescribed vector.

## Sources

- Shouwu Zhang, *Positive Line Bundles on Arithmetic Varieties*, for the section criterion and comparison problem.
