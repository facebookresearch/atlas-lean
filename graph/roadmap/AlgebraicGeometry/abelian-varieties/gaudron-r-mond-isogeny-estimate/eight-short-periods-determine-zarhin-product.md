# Eight short periods determine the Zarhin product of a simple abelian variety

Let $A$ be a $k$-simple [abelian variety](../abelian-schemes/abelian-scheme.md) of dimension $g$ over a number field $k$, all of whose endomorphisms are defined over $k$. Let $Z(A) = (A \times \widehat A)^4$, with $\widehat A$ the [dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md) and a principal [polarization](../rigidity-line-bundles-and-duality/polarization.md) over $k$ from [Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md). Fix a complex embedding $\sigma_0 \colon k \hookrightarrow \mathbb{C}$ and let $\Omega_{Z(A)_{\sigma_0}} \subset t_{Z(A)_{\sigma_0}}$ be the [period lattice](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md) of $Z(A)_{\sigma_0}$. For every [free family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md) $(\omega_1, \dots, \omega_{16g})$ of $\Omega_{Z(A)_{\sigma_0}}$, there is a subset $S \subset \{\omega_1, \dots, \omega_{16g}\}$ of cardinality $8$ such that the only abelian subvariety of $Z(A)_{\sigma_0}$ whose tangent space contains $S$ is $Z(A)_{\sigma_0}$ itself.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [Dual abelian variety](../rigidity-line-bundles-and-duality/dual-abelian-variety.md)
- [Zarhin's trick](../rigidity-line-bundles-and-duality/zarhin-trick.md)
- [Polarization](../rigidity-line-bundles-and-duality/polarization.md)
- [The exponential and the lattice of periods of a complex abelian variety](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md)

## Expansion

- Define a number field as a finite field extension of $\mathbb{Q}$ (used without definition in Gaudron and Rémond 2014, §8, Lemme 8.3, pp. 2093–2094).
- Define a $k$-simple abelian variety over $k$ as a nonzero abelian variety over $k$ having no nonzero proper abelian subvariety defined over $k$ (used without definition in Gaudron and Rémond 2014, §8, Lemme 8.3, pp. 2093–2094).
- Prove that if $A$ is $k$-simple and all its endomorphisms are defined over $k$, then $A_{\sigma_0}$ is simple over $\mathbb{C}$ (Gaudron and Rémond 2014, §8, proof of Lemme 8.3, p. 2093).
- Prove that every abelian subvariety of $A_{\sigma_0}^8$ for a simple complex abelian variety $A_{\sigma_0}$ of dimension $g$ has dimension in $\{0, g, \dots, 8g\}$ (Gaudron and Rémond 2014, §8, proof of Lemme 8.3, p. 2093).

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>: Lemme 8.3, pp. 2093–2094.
