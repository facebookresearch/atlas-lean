# Completeness of the characters of a flat two-torus

Let $X=\mathbb R^2/\Gamma$ be the flat torus of a full-rank lattice $\Gamma\subset\mathbb R^2$, with probability Haar measure $\mu$ and angular dual lattice $\Lambda$, as in [The flat two-torus of a planar lattice](flat-two-torus-of-a-planar-lattice.md). The characters $e_k(z)=e^{ik\cdot z}$, $k\in\Lambda$, form an orthonormal basis of the complex Hilbert space $L^2(X,\mu)$: they are orthonormal, and every $f\in L^2(X,\mu)$ is the $L^2$-convergent sum $\sum_{k\in\Lambda}\hat f(k)e_k$ with $\hat f(k)=\int_Xf(z)e^{-ik\cdot z}\,d\mu(z)$. With the basis $k_1,k_2$ of $\Lambda$ dual to $g_1,g_2$ ($k_i\cdot g_j=2\pi\delta_{ij}$), the map $(n_1,n_2)\mapsto n_1k_1+n_2k_2$ is a bijection from $\mathbb Z^2$ onto $\Lambda$, and $e_{n_1k_1+n_2k_2}(\Phi(s,t))=e^{2\pi i(n_1s+n_2t)}$, so every index in $\mathbb Z^2$ occurs.

## Depends on

- [The flat two-torus of a planar lattice](flat-two-torus-of-a-planar-lattice.md)
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Fourier monomials are orthonormal on the unit torus](../../../Physics/quantum-field-theory/free-scalar-field/fourier-monomial-orthonormality.md): composed with $\Phi$.
- [Transporting a measure along a function](../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md): $\mu$ is the pushforward of the unit-torus measure under $\Phi$, so integrals over $X$ are integrals over $(\mathbb R/\mathbb Z)^2$ of the composites with $\Phi$.
- [Existence of a dual basis for a perfect pairing](../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/dual-bases-of-perfect-pairings/exists-dual-basis.md): for the pairing $(k,x)\mapsto k\cdot x/(2\pi)$ of $\mathbb R^2$ with itself, the basis $k_1,k_2$ dual to $g_1,g_2$.

## Expansion

- Check this statement against [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (Appendix 4.B, (4.B.6)–(4.B.9), printed p. 171)][ivrii2021pde].
- Prove completeness, for instance from the density of trigonometric polynomials in the continuous functions on the unit torus.

## Sources

- [Victor Ivrii, *Partial Differential Equations*, University of Toronto APM346, 7 June 2021 snapshot (Appendix 4.B, (4.B.6)–(4.B.9), printed p. 171)][ivrii2021pde], for the lattice Fourier expansion on the flat torus.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=181
