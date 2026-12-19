# Detecting an irrational rotation by continuous functions

For a homeomorphism $f$ of the circle, consider continuous complex functions $v\ne0$ satisfying $v\circ f=\lambda v$ **everywhere**. The test here is whether a countable family of these eigenfunctions spans a uniformly dense subspace of $C(\mathbb T,\mathbb C)$. It does not involve a choice of invariant probability or density in a space of square-integrable functions.

## Expansion

- A rotation, and any homeomorphism topologically conjugate to it, satisfies the uniform-span test. The characters $z\mapsto e^{2\pi i m z}$ for $m\in\mathbb Z$ are eigenfunctions of $R_a$ with eigenvalues $e^{2\pi i m a}$, and finite linear combinations approximate every continuous function uniformly. Pullback by a conjugacy preserves uniform distances and the eigenfunction equation.
- If $(v_j)_{j\ge1}$ witnesses the test, normalise each function to have supremum norm one. Then $d_v(x,y)=\sum_{j\ge1}2^{-j}|v_j(x)-v_j(y)|$ is a compatible metric for which $f$ is an isometry. Surjectivity gives $|\lambda_j|=1$; density separates distinct points, and uniform convergence of the metric series and compactness give compatibility.
- If this metric exists and $f$ has a dense two-sided orbit, all its two-sided orbits are dense. For a point $y$ and target $z$, choose two points $f^i(x),f^j(x)$ of the dense orbit close respectively to $y,z$. The isometry $f^{j-i}$ carries the first approximation to the second without magnifying its error.
- A circle homeomorphism is topologically conjugate to an irrational rotation exactly when it has a dense two-sided orbit and satisfies the uniform-span test. In the reverse direction every orbit is dense, ruling out periodic points. A reversing map would have a fixed point (its decreasing real lift crosses the diagonal); a preserving map with a rational angle would have a periodic point. The irrational rotation factor is therefore injective. The uniform-span test alone would also accept the identity.

## Depends on

- [Fibres of the irrational rotation coordinate](irrational-rotation-fibres.md)

## Proof depends on

- [Uniform approximation by Cesàro–Fourier means](../../../Analysis/harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), Orsay M2, 2026–27, E.107, pp. 377–378, solution pp. 400–403. The isometry argument above only needs density of the other orbits, not the full compact group construction in part (3).
- Yves Benoist and Frédéric Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §5.2, p. 39 (uniform density of the characters’ span).
