# The invariant law above an irrational rotation

Let $f$ be an orientation-preserving circle homeomorphism of irrational rotation number $a$. Write $h$ for a continuous monotone degree-one factor onto $R_a$ and $K$ for the unique minimal set. A nondegenerate fibre of $h$ obstructs a conjugacy on the whole circle, but none of those fibres is seen by an invariant probability.

## Expansion

- Let $Z$ consist of the rotation values with a nondegenerate fibre. For any $f$-invariant Borel probability $\mu$, the image $h_*\mu$ is normalised Haar measure $m$: it is invariant under the irrational rotation, whose only invariant probability is $m$. The countable invariant set $Z$ has $m$-mass zero, so $h^{-1}(Z)$, **including the endpoints**, has $\mu$-mass zero.
- There is exactly one invariant Borel probability for $f$. Existence follows by compactness and continuity. On $\mathbb T\setminus Z$ the inverse fibre map $s$ selects the sole point above each value; it is continuous in the relative topologies (compactness forces all subsequential limits into that singleton fibre). Every candidate law is therefore $s_*(m|_{\mathbb T\setminus Z})$. On the two invariant conull complements, $h$ and $s$ are inverse and intertwine the maps.
- This law has no atoms and its support is exactly $K$. Any point mass would give a point mass in the image. The complement of $K$ lies in $h^{-1}(Z)$; the support is a nonempty closed invariant subset of $K$, so minimality gives equality. Gap endpoints belong to the support without carrying any mass themselves.
- The unique law is also the unique measure of maximal entropy: both its metric entropy and the topological entropy of $f$ are zero. Uniqueness here uses the irrational rotation number, not just the vanishing of entropy.

## Depends on

- [Fibres of the irrational rotation coordinate](irrational-rotation-fibres.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
- [Isomorphism modulo null sets](../../ergodic-theory/kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [How many names can circle cuts distinguish?](names-from-circle-cuts.md)

## Proof depends on

- [Existence of an invariant probability on a compact metric space](../../ergodic-theory/krylov-bogolyubov.md)

## Sources

- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §5.2, Proposition 5.2, pp. 39–40, applied in dimension one to the rotation downstairs.
- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, Theorem 9.5 and its fibre description, pp. 212–215; E.86(2), p. 364. The hint on p. 366 concerns part (1), for nonexpanding maps. The singleton-fibre argument gives uniqueness for part (2) without assuming that $f$ preserves ordinary arc length.
