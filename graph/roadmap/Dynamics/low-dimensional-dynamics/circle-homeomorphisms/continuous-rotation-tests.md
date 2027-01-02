# Detecting an irrational rotation by continuous functions

For a homeomorphism $f$ of the circle, consider continuous complex functions $v\ne0$ satisfying $v\circ f=\lambda v$ **everywhere**. The test here is whether a countable family of these eigenfunctions spans a uniformly dense subspace of $C(\mathbb T,\mathbb C)$. It does not involve a choice of invariant probability or density in a space of square-integrable functions.

A circle homeomorphism is topologically conjugate to an irrational rotation exactly when it has a dense two-sided orbit and satisfies the uniform-span test.

## Expansion

- The [character eigenfunction formula](circle-rotation-character-eigenvalues.md) and uniform Fejér approximation give the test for every rotation. [Pullback by a conjugacy](uniform-eigenfunction-span-conjugacy.md) preserves uniform distances and transports the eigenfunction equation, so the test also holds for maps conjugate to a rotation.
- Normalize the witnessing functions to have supremum norm one and apply the [invariant metric lemma](eigenfunction-invariant-metric.md). Surjectivity forces each eigenvalue to have modulus one. Density gives point separation, and the uniform bound on the series tails and compactness give compatibility with the original topology.
- Apply the [dense-orbit lemma for isometries](isometry-dense-orbits.md). Given $y,z$, approximate them by $f^i(x_0)$ and $f^j(x_0)$ on the dense orbit. The iterate $f^{j-i}$ carries the first orbit point to the second while preserving the distance from $y$ to the first point.
- For the forward implication of the characterization, irrational rotations have dense two-sided orbits, and a conjugacy carries those orbits to dense orbits. For the reverse implication, every orbit is dense by the preceding steps, so none is periodic. An orientation-reversing homeomorphism has a fixed point because its decreasing real lift crosses the diagonal. An orientation-preserving homeomorphism with rational rotation number has a periodic point. Thus the rotation number is irrational. A nontrivial fibre of the irrational rotation factor contains an arc with nonempty interior; its iterates lie in distinct fibres, so a two-sided orbit can meet that interior at most once, contrary to density. The factor is therefore injective and hence a conjugacy. The uniform-span test alone also accepts the identity, the rotation by zero, whose orbits are singletons.

## Depends on

- [Fibres of the irrational rotation coordinate](irrational-rotation-fibres.md)

## Proof depends on


- [Uniform approximation by Cesàro–Fourier means](../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)
- [Conjugacy preserves a uniformly dense eigenfunction span](uniform-eigenfunction-span-conjugacy.md)
- [Circle characters are eigenfunctions of rotations](circle-rotation-character-eigenvalues.md)
- [A uniformly dense eigenfunction span gives an invariant metric](eigenfunction-invariant-metric.md)
- [One dense two-sided orbit of an isometry makes every orbit dense](isometry-dense-orbits.md)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, E.107, pp. 377–378, solution pp. 400–403. The isometry argument above only needs density of the other orbits, not the full compact group construction in part (3).
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §5.2, p. 39 (uniform density of the characters’ span).
