# Hermitian spectra from unlabeled random expectations

Let $A$ be a Hermitian operator on a nonzero finite-dimensional **complex** Hilbert space. Draw a unit vector $v$ uniformly on its unit sphere (the unitarily invariant probability). Observe only the exact law $\mu$ of the real number $X=\langle v,Av\rangle$; the vector label and even the dimension $d$ are not supplied. This is the law of an expectation in a random state, not the law of drawing an eigenvalue in one fixed state.

If $\mu$ is not a point mass, it determines $d$ and every eigenvalue with its multiplicity, hence the unitary equivalence class of $A$. For a compactly supported real probability, define at real $z$ above its support

$$ M_k(z)=\int (z-x)^{-k}\,d\mu(x),\qquad k=1,2,\ldots.$$

Call this transform rational if it agrees there, or just for all sufficiently large real $z$, with a rational function. For realizable nonscalar data **the dimension is the least $k$ with $M_k$ rational**, and at that order $1/M_d(z)=\det(zI-A)$. A point mass at $x$ is realized exactly by the scalar operators $xI$, in every positive dimension. More generally, an arbitrary compactly supported probability is realizable in a specified dimension $k$ exactly when $1/M_k$ agrees near infinity with a monic polynomial of degree $k$ having only real roots.

There are two finite-data conclusions. If $d$ is known, the moments of orders $1$ through $d$ determine the spectrum; for each $d\ge1$ there are two Hermitian operators on $\mathbb C^d$ with different spectra whose random expectations have equal moments of orders $1$ through $d-1$. If only $d\le D$ is known, take $R=\lfloor(D+1)^2/4\rfloor$. The moments of orders $1$ through $2R-D$ suffice to distinguish all nonscalar realizations under this cap, and to identify a scalar value (not its dimension). The capped count is a sufficient one, not asserted optimal. These statements use exact moments, not finitely many random draws.

## Depends on

- [Characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md)
- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md)

## Expansion

A good expansion links:

- The unitarily invariant probability on the unit sphere of $\mathbb C^d$: it exists and is unique.
- For $v$ drawn from that probability, $(|v_1|^2,\ldots,|v_d|^2)$ is uniform on the simplex $\{u_j\ge0,\ \sum_ju_j=1\}$.
- For a compactly supported real probability with moments $m_j$, the expansion $M_k(z)=\sum_{j\ge0}\binom{k+j-1}{j}m_jz^{-k-j}$ for large real $z$.
- A derivative of a rational function has zero residue at every pole.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5), printed p. 64, for the unit-state expectation; §2.2, (2.16)–(2.17), printed p. 67, for the quadratic form and its labeled polarization identity.

The main result is derived here.
