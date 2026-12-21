# Norm bound for the eight product periods in the Zarhin product

Let $A$ and $B$ be [abelian varieties](../abelian-schemes/abelian-scheme.md) over a number field $k$ of dimensions $g$ and $b$ with $g \le b$, with $A$ $k$-simple and all endomorphisms of $A \times B$ defined over $k$. Let $Z = Z(A) \times Z(B)^{128b}$ with the product principal [polarization](../rigidity-line-bundles-and-duality/polarization.md), where $Z(C) = (C \times \widehat C)^4$ with [dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md) $\widehat C$ carries a principal polarization over $k$ by [Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md). For each complex embedding $\sigma \colon k \hookrightarrow \mathbb{C}$, equip the tangent space and [period lattice](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md) $\Omega_{Z_\sigma}$ with the Hermitian norm $\lVert \cdot \rVert_\sigma$ given by [the Riemann form](autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md) of the product polarization, and write $\lambda, \Lambda$ for the first and last [successive minima](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/successive-minima-properties.md). Let $\sigma_0 \colon k \hookrightarrow \mathbb{C}$ minimize $g^2 / \lambda(\Omega_{Z(A)_{\sigma_0}})^2 + 16b^3 / \lambda(\Omega_{Z(B)_{\sigma_0}})^2$. Choose [free families](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) $(\omega_1, \dots, \omega_{16g})$ of $\Omega_{Z(A)_{\sigma_0}}$ and $(\chi_1, \dots, \chi_{16b})$ of $\Omega_{Z(B)_{\sigma_0}}$ satisfying $\lVert \omega_\ell \rVert_{\sigma_0} \le \Lambda(\Omega_{Z(A)_{\sigma_0}})$ and $\lVert \chi_j \rVert_{\sigma_0} \le \Lambda(\Omega_{Z(B)_{\sigma_0}})$, reindexed so that $\omega_1, \dots, \omega_8$ are the [eight short periods determining the Zarhin product](eight-short-periods-determine-zarhin-product.md). For $1 \le i \le 8$, set $\varpi_i = (\omega_i, \mathbf{0}, \dots, \mathbf{0}, \chi_1, \dots, \chi_{16b}, \mathbf{0}, \dots, \mathbf{0}) \in \Omega_{Z_{\sigma_0}}$, where $\chi_j$ occupies factor $16b(i - 1) + j + 1$ of $Z$. Then every $i \in \{1, \dots, 8\}$ satisfies

$$\lVert \varpi_i \rVert_{\sigma_0}^2 \le e^{12.5} b^4 \max(1, h_F(A), h_F(B)),$$

where $h_F(C) = [L : \mathbb{Q}]^{-1}(\log \#(\omega / s \mathcal{O}_L) - \sum_{\sigma : L \to \mathbb{C}} \log \|s\|_\sigma)$ is the stable Faltings height of a $d$-dimensional abelian variety $C$ over $k$, computed on a semi-abelian model $\mathcal{C}$ over a finite extension $L/k$ of semistable reduction with $\omega = \varepsilon^* \Omega^d_{\mathcal{C}/\mathcal{O}_L}$, any nonzero $s \in \omega$, and original Faltings metrics $\|s\|_\sigma^2 = 2^{-d} \int_{C_\sigma(\mathbb{C})} |s \wedge \bar s|$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [The exponential and the lattice of periods of a complex abelian variety](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md)
- [The Riemann form of an invertible sheaf on a complex abelian variety](autissier-matrix-lemma-proof/riemann-form-of-an-invertible-sheaf.md)
- [Successive minima of a positive definite form on the integral lattice](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/successive-minima-properties.md)
- [Eight short periods determine the Zarhin product of a simple abelian variety](eight-short-periods-determine-zarhin-product.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Transference bound for the period lattice of a polarized abelian variety](period-lattice-transference-bound.md)
- [Autissier's matrix lemma](autissier-matrix-lemma-proof/matrix-lemma.md)
- [Raynaud's estimate for the Faltings height under isogeny](../stable-faltings-height/raynaud-isogeny-estimate/isogeny-height-estimate.md)

## Expansion

- Define a number field as a finite field extension of $\mathbb{Q}$ (used without definition in Gaudron and Rémond 2014, §8, Lemme 8.4, p. 2094).
- Define a $k$-simple abelian variety over $k$ as a nonzero abelian variety over $k$ having no nonzero proper abelian subvariety defined over $k$ (used without definition in Gaudron and Rémond 2014, §8, Lemme 8.4, p. 2094).
- Prove the numerical inequality $\frac{6 \times 16^2}{(7/8)\pi}(136 + 68\log(16\pi^2)) \le e^{12.5}$ (Gaudron and Rémond 2014, proof of Lemme 8.4, p. 2094).

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>: Lemme 8.4, p. 2094.
