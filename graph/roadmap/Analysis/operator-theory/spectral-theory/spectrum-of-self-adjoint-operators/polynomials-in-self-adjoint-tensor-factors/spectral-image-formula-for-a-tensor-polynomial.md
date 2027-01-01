# Spectral image formula for a tensor polynomial

Let $A_j$ be self-adjoint operators acting in separate Hilbert tensor factors, and let $\overline{T_P}$ be the graph closure of the tensor polynomial for a real polynomial $P$. Its spectrum is

$$\sigma(\overline{T_P})=\overline{\{P(x_1,\ldots,x_n):x_j\in\sigma(A_j)\text{ for all }j\}}.$$

The closure on the right is ordinary closure in $\mathbb R$. For a closed operator $B$, $z$ is outside $\sigma(B)$ exactly when $B-zI:D(B)\to H$ is bijective with bounded inverse on the whole Hilbert space.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Closable operator and its closure](../../../symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md)
- [Tensor polynomial on the common power domain](tensor-polynomial-on-the-common-power-domain.md)
- [Closedness of a partial linear map](../../partial-hilbert-operators/closed-partial-linear-map.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on


- [Self-adjoint closure of a real tensor polynomial](self-adjoint-closure-of-a-real-tensor-polynomial.md)
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): use spectral localization near the chosen factor spectral values to control powers on the approximate eigenvectors.
- [Inverse multiplier outside the closed polynomial image](tensor-polynomial-inverse-multiplier.md)

## Expansion

Establish that each polynomial value at a tuple of factor spectral points belongs to the spectrum by constructing a tensor-product Weyl sequence on the common power domain; then use closedness of the spectrum to include the closure of those values. Justify convergence of the residual for every monomial, not just the first-power residuals in the factors. One route is to choose unit factor vectors in the ranges of spectral projections onto shrinking intervals about the respective spectral points and prove convergence of the residuals for all powers through the degree of the polynomial. The proof of Theorem 4.17 asserts the Weyl-sequence step without giving this localization construction.

For the opposite inclusion, decompose each factor into an orthogonal sum of at most countably many nonzero cyclic reducing subspaces (the factors are separable, and one unit vector from each subspace gives an orthonormal family) and identify the closed tensor polynomial with the direct sum of the maximal multiplication operators on the resulting product-measure blocks. Show that each cyclic measure in factor $j$ is supported on $\sigma(A_j)$. For a real $z$ outside the closed polynomial image, separation gives a single lower bound $\varepsilon>0$ for $|P(x)-z|$ on the product of the full factor spectra, hence almost everywhere on every block. Use the block inverse multipliers, each bounded in norm by $1/\varepsilon$, to obtain a bounded direct-sum inverse, verifying that its range lies in the domain of the closed tensor polynomial.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=155), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.4, (2.69)–(2.71), p. 83, multiplier test (2.75)–(2.77), p. 84; §4.6, Theorem 4.17, (4.53) and the second paragraph of its proof, p. 143.
