# Transference bound for the period lattice of a polarized abelian variety

Let $(A, \mathcal{L})$ be a polarized complex [abelian variety](../abelian-schemes/abelian-scheme.md) of dimension $g$, with [polarization](../rigidity-line-bundles-and-duality/polarization.md) $\mathcal{L}$, [period lattice](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md) $\Omega_A \subset t_A$, and Hermitian norm induced by [the Riemann form of $\mathcal{L}$](autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md). Let $e(\mathcal{L})$ be the exponent of the finite group $\operatorname{Ker} \phi_{\mathcal{L}}$, and let $\lambda(\Omega_A) = \lambda_1(\Omega_A) \le \dots \le \lambda_{2g}(\Omega_A) = \Lambda(\Omega_A)$ be the first and last [successive minima](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/successive-minima-properties.md) of $\Omega_A$. Then

$$1 \le \lambda(\Omega_A) \Lambda(\Omega_A) \le 2g\,e(\mathcal{L}) \le 2g\,h^0(A, \mathcal{L}).$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [The exponential and the lattice of periods of a complex abelian variety](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md), for the full period lattice in dimension $g \ge 1$.
- [The Riemann form of an invertible sheaf on a complex abelian variety](autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md)
- [Positive definiteness of the Riemann form](autissier-matrix-lemma-proof/riemann-form-positive-definite-iff-ample.md), for the Hermitian norm.
- [Successive minima of a positive definite form on the integral lattice](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/successive-minima-properties.md), in the squared-norm convention.
- [First minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/first-minimum.md), for $\lambda$ in the norm convention.
- [Last minimum](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/last-minimum.md), for $\Lambda$ in the same convention.
- [Exponent of a group](../../../GroupTheory/orders-and-spectra/the-exponent-of-a-group/the-least-common-power-that-kills-every-element.md), for $e(\mathcal{L})$.
- [Global sections over the base field](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/sections-functor.md), for $h^0(A, \mathcal{L}) = \dim_{\mathbb{C}} \Gamma(A, \mathcal{L})$.

## Proof depends on

- [Real dimension of a complex vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/real-rank-of-a-complex-vector-space/doubling-finite-rank-on-restriction-to-the-reals.md), for $\dim_{\mathbb{R}} t_A = 2g$.
- [Finiteness of coherent cohomology](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for finite-dimensionality of $H^0(A, \mathcal{L})$.
- [Line bundles on abelian varieties](../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), item 3, for nonvanishing of $H^0(A, \mathcal{L})$ when $\mathcal{L}$ is ample.

## Expansion

- Banaszczyk's transference bound $1 \le \lambda(\Omega_A^\ast) \Lambda(\Omega_A) \le 2g$ for the polar lattice $\Omega_A^\ast = \{x \in t_A : \forall \omega \in \Omega_A,\ E(ix, \omega) \in \mathbb{Z}\}$, where $E$ is the imaginary part of the Hermitian form of $\mathcal{L}$ (Banaszczyk 1993, Theorem 2.1).
- The isomorphism $i\Omega_A^\ast / \Omega_A \cong \operatorname{Ker} \phi_{\mathcal{L}}$ (Birkenhake and Lange 2004, p. 37).
- The divisibility $e(\mathcal{L}) \mid h^0(A, \mathcal{L})$ (Gaudron and Rémond 2014, §3, proof of Corollaire 3.6, p. 2072).

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>: Proposition 3.5 and Corollaire 3.6, p. 2072.
- W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*, Math. Ann. 296 (1993), 625–635: Theorem 2.1.
- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, Springer, 2004, p. 37.
