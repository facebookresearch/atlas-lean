# Algebraicity of the space of Hodge classes of bounded norm

This page plans the theorem of Cattani, Deligne and Kaplan in the form for pairs of a point and a Hodge class.

Let $S$ be a smooth connected quasi-projective complex algebraic variety and $(\mathbb V_{\mathbb Z},\mathcal F^\bullet,Q)$ a polarized variation of integral Hodge structure of even weight $2p$ on $S$, and let $\Lambda=\mathbb V_{\mathbb Z}/\mathrm{torsion}$. For an integer $K\ge0$ let $S^{(K)}$ be the [space of the pairs](space-of-hodge-classes-of-bounded-norm.md) $(s,\lambda)$ of a point $s\in S$ and a class $\lambda\in\Lambda_s$ of type $(p,p)$ with squared norm $Q(\lambda,\lambda)\le K$. It is an analytic space with a proper map to $S$ that has finite fibres.

**Goal.** Show that $S^{(K)}$ is algebraic and finite over $S$: there is an algebraic variety with a finite morphism to $S$ whose associated analytic space over $S$ is $S^{(K)}$.

This form of the goal is provisional. The hypotheses on $S$ and on the variation, the lattice and the space of pairs have to be compared with Theorem 1.1 of the article cited below before the goal is stated as that theorem.

## Depends on

- [The space of Hodge classes of bounded norm is analytic and finite over the base](space-of-hodge-classes-of-bounded-norm.md)

## Proof depends on

- [Schmid's $\mathrm{SL}_2$-orbit theorem and limiting mixed Hodge structure](../variations-of-hodge-structure/schmid-sl2-orbit-theorem.md)
- [Schmid's nilpotent orbit theorem](../variations-of-hodge-structure/schmid-nilpotent-orbit-theorem.md)
- [GAGA](../complex-analytic-spaces-and-gaga/general-analytic-geometry/gaga.md)

## Expansion

First compare the goal with Theorem 1.1 of the article: whether it is about the space of pairs, for which $S$, for which lattice and which $K$, and whether it says that the space is finite over $S$. The steps below also depend on this comparison. A full expansion should decompose the proof of Cattani, Deligne and Kaplan (or the o-minimal proof of Bakker, Klingler and Tsimerman) into:

- the reduction to the statement that $S^{(K)}$ extends to an analytic space that is finite over a smooth compactification $\bar S$ whose boundary $D=\bar S\setminus S$ has simple normal crossings; then GAGA gives the algebraic structure;
- the multivariable $\mathrm{SL}_2$-orbit theorem of Cattani, Kaplan and Schmid (1986) on polydisks $(\Delta^*)^r\times\Delta^s$ near $D$, with uniform asymptotic estimates of the Hodge norm on Siegel sectors;
- the finiteness of the integral monodromy orbits of the Hodge classes of squared norm at most $K$ near $D$, and the analyticity of the closure.

## Sources

- E. Cattani, P. Deligne, and A. Kaplan, *On the locus of Hodge classes*, [J. Amer. Math. Soc. 8 (1995), 483–506](https://doi.org/10.1090/S0894-0347-1995-1273413-2), Theorem 1.1.
- B. Bakker, B. Klingler, and J. Tsimerman, *Tame topology of arithmetic quotients and algebraicity of Hodge loci*, [J. Amer. Math. Soc. 33 (2020), 917–939](https://doi.org/10.1090/jams/952), for another proof of the algebraicity of Hodge loci.
