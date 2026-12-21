# Transference bound for the period lattice of a polarized abelian variety

Let $(A, \mathcal{L})$ be a polarized complex [abelian variety](../abelian-schemes/abelian-scheme.md) of dimension $g$, with [polarization](../rigidity-line-bundles-and-duality/polarization.md) $\mathcal{L}$, [period lattice](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md) $\Omega_A \subset t_A$, and Hermitian norm induced by [the Riemann form of $\mathcal{L}$](autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md). Let $e(\mathcal{L})$ be the exponent of the finite group $\operatorname{Ker} \phi_{\mathcal{L}}$, and let $\lambda(\Omega_A) = \lambda_1(\Omega_A) \le \dots \le \lambda_{2g}(\Omega_A) = \Lambda(\Omega_A)$ be the first and last [successive minima](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/successive-minima-properties.md) of $\Omega_A$. Then

$$1 \le \lambda(\Omega_A) \Lambda(\Omega_A) \le 2g\,e(\mathcal{L}) \le 2g\,h^0(A, \mathcal{L}).$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [The exponential and the lattice of periods of a complex abelian variety](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md)
- [The Riemann form of an invertible sheaf on a complex abelian variety](autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md)
- [Successive minima of a positive definite form on the integral lattice](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/successive-minima-properties.md)

## Proof depends on

None.

## Expansion

- Define the dimension $h^0(A, \mathcal{L})$ of the space of global sections of an invertible sheaf $\mathcal{L}$ on a complex abelian variety $A$ (used without definition in Gaudron and Rémond 2014, Proposition 3.5 and Corollaire 3.6, p. 2072).
- Prove Banaszczyk's transference bound $1 \le \lambda(\Omega_A^\ast) \Lambda(\Omega_A) \le 2g$ for the polar lattice $\Omega_A^\ast = \{x \in t_A : \forall \omega \in \Omega_A,\ E(ix, \omega) \in \mathbb{Z}\}$ with respect to the Riemann form $E$ (Banaszczyk 1993, Theorem 2.1).
- Prove that $i\Omega_A^\ast / \Omega_A \cong \operatorname{Ker} \phi_{\mathcal{L}}$ (Birkenhake and Lange 2004, p. 37).
- Prove that the exponent $e(\mathcal{L})$ of $\operatorname{Ker} \phi_{\mathcal{L}}$ divides $h^0(A, \mathcal{L})$ (Gaudron and Rémond 2014, §3, proof of Corollaire 3.6, p. 2072).

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>: Proposition 3.5 and Corollaire 3.6, p. 2072.
- W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*, Math. Ann. 296 (1993), 625–635: Theorem 2.1.
- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, Springer, 2004, p. 37.
