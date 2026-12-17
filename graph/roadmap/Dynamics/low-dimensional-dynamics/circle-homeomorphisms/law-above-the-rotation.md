# The invariant law above an irrational rotation

Let $f$ be an orientation-preserving circle homeomorphism of irrational rotation number $a$. Write $h$ for a continuous monotone degree-one factor onto $R_a$ and $K$ for the unique minimal set. A nondegenerate fibre of $h$ obstructs a conjugacy on the whole circle, but none of those fibres is seen by an invariant probability.

## Expansion

- Let $Z$ be the set of values $y$ for which $h^{-1}(\{y\})$ contains more than one point. Show that $h_*\mu$ is $R_a$-invariant for every $f$-invariant Borel probability $\mu$, and hence equals normalized Haar measure $m$ by uniqueness for the rotation. Use countability and rotation invariance of $Z$ to identify the invariant null sets downstairs and upstairs: $m(Z)=0$ and $\mu(h^{-1}(Z))=0$. The latter removes the entire nondegenerate fibres, including their endpoints.
- Obtain existence of an invariant probability from compactness and continuity. On $\mathbb T\setminus Z$, let $s(y)$ be the unique point above $y$. Prove continuity in the relative topologies: compactness gives convergent subsequences, and continuity of $h$ forces each subsequential limit into the prescribed singleton fibre. Deduce that every invariant probability equals $s_*(m|_{\mathbb T\setminus Z})$ and that $h$ and $s$ are inverse measure-preserving maps intertwining the dynamics on the invariant conull complements.
- Show that the invariant law is atomless, since a positive point mass would give a positive point mass in its Haar pushforward. Use $\mathbb T\setminus K\subseteq h^{-1}(Z)$ to put the support inside $K$. The support is nonempty, closed and invariant, so minimality gives equality with $K$. In particular, gap endpoints belong to the support but each has zero mass.
- Transfer zero metric entropy from the rotation using the isomorphism modulo null sets, and derive zero topological entropy for $f$ using the circle-cut itinerary bound. Conclude that the invariant probability is the unique measure of maximal entropy: vanishing entropy gives maximality, while uniqueness comes from the irrational rotation number.

## Depends on

- [Fibres of the irrational rotation coordinate](irrational-rotation-fibres.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Isomorphism modulo null sets](../../ergodic-theory/kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [How many names can circle cuts distinguish?](names-from-circle-cuts.md)

## Proof depends on


- [Existence of an invariant probability on a compact metric space](../../ergodic-theory/krylov-bogolyubov.md)
- [Haar probability is the unique invariant law of an irrational rotation](irrational-rotation-haar-uniqueness.md)
- [The irrational rotation has entropy zero](../../ergodic-theory/kolmogorov-sinai-entropy/ks-entropy-add-circle-rotation-eq-zero.md)

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §5.2, Proposition 5.2, pp. 39–40, applied in dimension one to the rotation downstairs.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, Theorem 9.5 and its fibre description, pp. 212–215; E.86(2), p. 364. The hint on p. 366 concerns part (1), for nonexpanding maps. The singleton-fibre argument gives uniqueness for part (2) without assuming that $f$ preserves ordinary arc length.
