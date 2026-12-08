# Hilbert's tenth problem is undecidable over rings of integers of totally real fields, possibly of infinite degree, with a finite extension carrying an elliptic curve of positive rank whose group of points is finitely generated

Let $K_\infty$ be a totally real, possibly infinite, algebraic extension of $\mathbb{Q}$ with a finite extension over which some elliptic curve has a finitely generated group of points of positive rank. Then $\mathbb{Z}$ is existentially definable and Hilbert's tenth problem is undecidable over the ring of integers of $K_\infty$, and also over that of each quadratic extension of $K_\infty$ with a real embedding, and of every quadratic extension of $K_\infty$ when $K_\infty$ has a totally real extension of degree $2$.

An algebraic extension of $\mathbb{Q}$ is *totally real* when every embedding of it into $\mathbb{C}$ has image in $\mathbb{R}$; it may have infinite degree. For an algebraic extension $M$ of $\mathbb{Q}$, $\mathcal{O}_M$ denotes the integral closure of $\mathbb{Z}$ in $M$.

**Theorem (Shlapentokh).** Let $K_\infty$ be a totally real, possibly infinite, algebraic extension of $\mathbb{Q}$. Let $U_\infty$ be a finite extension of $K_\infty$ such that there is an elliptic curve $E$ defined over $U_\infty$ with $E(U_\infty)$ finitely generated and of positive rank.

1. $\mathbb{Z}$ is existentially definable over $\mathcal{O}_{K_\infty}$, and Hilbert's tenth problem over $\mathcal{O}_{K_\infty}$ is undecidable.
2. Let $G_\infty$ be an extension of degree $2$ of $K_\infty$; if $G_\infty$ has no real embeddings, assume in addition that $K_\infty$ has a totally real extension of degree $2$. Then $\mathbb{Z}$ is existentially definable over $\mathcal{O}_{G_\infty}$, and Hilbert's tenth problem over $\mathcal{O}_{G_\infty}$ is undecidable.

Conventions: when $K_\infty$ has infinite degree, $E(U_\infty)$ being finitely generated is a genuine restriction; no other condition is placed on the totally real field. Hilbert's tenth problem over these rings is understood, as in the source, for rings with a computable presentation, with coefficients from the ring.

## Depends on

- [Hilbert's tenth problem over a ring](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/hilbert-s-tenth-problem-over-a-ring.md)
- [Mordell–Weil rank of an elliptic curve](../../arithmetic-geometry/mordell-weil-rank-of-an-elliptic-curve.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Diophantine subsets of a ring](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/is-diophantine-set.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [The halting problem is undecidable by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)

## Expansion

The result generalizes Denef's theorem that $\mathbb{Z}$ is Diophantine over the ring of integers of a totally real field $K$ when some elliptic curve over $\mathbb{Q}$ satisfies $[E(K) : E(\mathbb{Q})] < \infty$. Elliptic curves replace the norm equations of earlier work: they need no cyclic extensions and work over rings of integers, but they require an elliptic curve of positive rank whose group of points over an infinite extension is finitely generated. All generators of $E(U_\infty)$ lie in some number field, so the rank stays constant along the number fields inside $U_\infty$ that contain it, which is what the elliptic-curve method of Denef, Poonen and Shlapentokh uses. The second difficulty over infinite extensions is bounding heights of elements, which the source handles with quadratic forms and divisibility over totally real fields and, to some extent, over their quadratic extensions. Undecidability follows from the existential definition of $\mathbb{Z}$ and Matiyasevich's theorem. The same paper treats large subrings and rings of $\mathcal{S}$-integers in such fields. A good expansion links Theorem 5.6 of the source (the existential definition of $\mathbb{Z}$ over $\mathcal{O}_{K_\infty}$, Main Theorem A restated, which follows from Theorem 5.4 for number fields), Theorem 7.9 (the same over $\mathcal{O}_{G_\infty}$), and the bounds on heights and the properties of elliptic curves of Sections 3 and 4 that they use.

## Sources

- Alexandra Shlapentokh, *Rings of algebraic numbers in infinite extensions of $\mathbb{Q}$ and elliptic curves retaining their rank*, Arch. Math. Logic 48 (2009), no. 1, 77–114, https://doi.org/10.1007/s00153-008-0118-y; clause 1 is Main Theorem A and clause 2 Main Theorem B, stated in Section 2 ("Preliminary results, definitions and the statement of the main theorem") of arXiv:0705.4324v1 and restated there as Theorem 5.6 (following from Theorem 5.4, which is stated relative to number fields) and Theorem 7.9.
