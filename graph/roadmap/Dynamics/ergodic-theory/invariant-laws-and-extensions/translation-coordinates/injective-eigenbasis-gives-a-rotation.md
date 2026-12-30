# An injective eigenbasis gives an isomorphism with a rotation

Let $T$ be an ergodic measure-preserving Borel map of a standard Borel probability space $(X, \mu)$. Let $(f_j)_{j \in J}$ be a countable Hilbert basis of the complex space $L^2(\mu)$ made of Borel functions $f_j : X \to \mathbb S^1$ with $f_j \circ T = \lambda_j f_j$ almost everywhere. Let $Q = (f_j)_j$, $R$ and $\nu = Q_*\mu$ be the coordinate map, the rotation of $(\mathbb S^1)^J$ and the law of the coordinates, as for [any countable family of eigenfunctions](the-joint-circle-law-of-countably-many-eigenfunctions.md). Assume that $Q$ is injective on a Borel set of full measure. Then $Q$ is an [isomorphism modulo null sets](../../kolmogorov-sinai-entropy/is-isomorphic-mod0.md) from $(X, \mu, T)$ to $((\mathbb S^1)^J, \nu, R)$.

The law $\nu$ need not be the Haar measure of $(\mathbb S^1)^J$. The conclusion uses the eigenfunction identities and the injectivity of $Q$; that the $f_j$ form a basis says that the system has discrete spectrum.

## Depends on

- [The joint circle law of countably many eigenfunctions](the-joint-circle-law-of-countably-many-eigenfunctions.md)
- [Isomorphism modulo null sets](../../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

None.

## Expansion

A good expansion links:

- a page for the image of a Borel set under an injective Borel map between standard Borel spaces: the image is Borel, and so is the inverse map on it;
- a page for the two invariant Borel sets of full measure, one in $X$ and one in $(\mathbb S^1)^J$, between which $Q$ is a bijection that intertwines $T$ and $R$.

It also compares the statement with the exercise cited below, whose injectivity hypothesis it keeps.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.53(5), pp. 166–167 and 174–175 (not read; unverified), for the setting: an ergodic system with discrete spectrum, a countable circle-valued eigenbasis, and an injective coordinate map.
- For the measurable inverse, the [Lusin–Souslin theorem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Constructions/Polish/Basic.lean#L833-L840).

The main result is derived here.
