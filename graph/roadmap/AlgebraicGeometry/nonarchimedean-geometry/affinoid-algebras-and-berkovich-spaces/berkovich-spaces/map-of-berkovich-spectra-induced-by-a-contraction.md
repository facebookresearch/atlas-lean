# Map of Berkovich spectra induced by a contraction

Let $A$ and $B$ be nonzero non-Archimedean $k$-Banach algebras over a complete non-Archimedean field $(k, |\cdot|)$, with [Berkovich spectra](berkovich-spectrum.md) $\mathcal{M}(A)$ and $\mathcal{M}(B)$. A contractive $k$-algebra homomorphism $\varphi : A \to B$, one with $\|\varphi(f)\|_B \le \|f\|_A$ for all $f \in A$ (a bounded homomorphism with $\|\varphi\| \le 1$), induces a continuous map $\mathcal{M}(\varphi) : \mathcal{M}(B) \to \mathcal{M}(A)$ via $|f|_{\mathcal{M}(\varphi)(y)} = |\varphi(f)|_y$.

## Depends on

- [Berkovich spectrum of a Banach algebra](berkovich-spectrum.md)
- [Non-Archimedean Banach algebra](nonarchimedean-banach-algebra.md): bounded and contractive homomorphisms.

## Proof depends on

- A map into a space carrying the topology induced by a map is continuous exactly when its composite with that map is continuous (Mathlib, `continuous_induced_rng`): applied to the map into the product of the evaluations.
- [A map into a product space is continuous iff each coordinate function is continuous](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md): the coordinate step, one evaluation at a time.

## Related topics

- [Comap Point](../nonarchimedean-analytic-spaces/comap-point.md): the same pullback of points for affinoid algebras.
- [Spectrum Functor](../nonarchimedean-analytic-spaces/spectrum-functor.md): the resulting contravariant functor on affinoid algebras.

## Sources

- Vladimir G. Berkovich, *Spectral Theory and Analytic Geometry over Non-Archimedean Fields*, Mathematical Surveys and Monographs 33, American Mathematical Society, 1990 ([doi:10.1090/surv/033](https://doi.org/10.1090/surv/033)), Section 1.2 (definition preceding Theorem 1.2.1), pp. 12–14.
- Michael Temkin, *Introduction to Berkovich Analytic Spaces*, in *Berkovich Spaces and Applications*, Lecture Notes in Mathematics 2119, Springer, 2015, pp. 3–66 ([doi:10.1007/978-3-319-11029-5_1](https://doi.org/10.1007/978-3-319-11029-5_1)), Section 2.1, pp. 7–10.
