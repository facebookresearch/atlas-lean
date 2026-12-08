# Serre's open-image theorem

For every elliptic curve $E$ without complex multiplication over a number field $K$, the image of the adelic Galois representation $\rho_{E, \infty} \colon G_K \to \mathrm{GL}_2(\widehat{\mathbb{Z}})$ is an open subgroup of finite index, and $\bar{\rho}_{E, \ell} \colon G_K \to \mathrm{GL}_2(\mathbb{F}_\ell)$ is surjective for all sufficiently large primes $\ell$.

**Theorem (Serre, 1972, §4 — Open-image theorem).** Let $K$ be a number field and let $E/K$ be an elliptic curve without complex multiplication over $\overline{K}$ (i.e. $\operatorname{End}_{\overline{K}}(E) = \mathbb{Z}$). Then:

1. (**Adelic open image**) The image $\rho_{E, \infty}(G_K)$ is an open (equivalently, finite-index) subgroup of $\mathrm{GL}_2(\widehat{\mathbb{Z}})$:

$$
\bigl[\mathrm{GL}_2(\widehat{\mathbb{Z}}) : \rho_{E, \infty}(G_K)\bigr] < \infty.
$$

2. (**Mod-$\ell$ surjectivity for almost all $\ell$**) There exists a finite set $S(E/K)$ of primes such that for every prime $\ell \notin S(E/K)$, the mod-$\ell$ representation $\bar{\rho}_{E, \ell} \colon G_K \to \mathrm{GL}_2(\mathbb{F}_\ell)$ is surjective (and in fact $\rho_{E, \ell^\infty}(G_K) = \mathrm{GL}_2(\mathbb{Z}_\ell)$).
3. (**$\ell$-adic openness for every $\ell$**) For every prime $\ell$, the $\ell$-adic image $\rho_{E, \ell^\infty}(G_K)$ is an open subgroup of $\mathrm{GL}_2(\mathbb{Z}_\ell)$ (Serre 1968, Chapter IV, §2.2).

## Expansion

This is a foundational umbrella theorem whose proof combines $\ell$-adic Lie theory, local inertia classifications, and global class field theory. Required sub-nodes include:

- Serre's $\ell$-adic Lie algebra theorem showing $\operatorname{Lie}(\rho_{E, \ell^\infty}(G_K)) = \mathfrak{gl}_2(\mathbb{Q}_\ell)$ for every prime $\ell$ when $E$ has no CM (Serre 1968, Ch. IV);
- Dickson's classification of maximal subgroups of $\mathrm{GL}_2(\mathbb{F}_\ell)$ and elimination of Borel, Cartan-normalizer, and exceptional images for sufficiently large $\ell$ using tame inertia characters of level $1$ and $2$ and global class field theory (Serre 1972, §4);
- Goursat's lemma / Serre's criterion upgrading surjectivity of $\bar{\rho}_{E, \ell}$ for all $\ell \notin S(E/K)$ to surjectivity of $\rho_{E, \ell^\infty}$ and finite index in the product $\prod_\ell \mathrm{GL}_2(\mathbb{Z}_\ell)$.

## Depends on

- [Adelic Galois representation of an elliptic curve](adelic-galois-representation-of-elliptic-curve.md)
- [Weil pairing and cyclotomic determinant of the Galois representation](weil-pairing-and-cyclotomic-determinant.md)
- [Galois image of an elliptic curve with complex multiplication](cm-elliptic-curve-galois-image.md)

## Proof depends on

- [Weil pairing and cyclotomic determinant of the Galois representation](weil-pairing-and-cyclotomic-determinant.md)
- [Dickson's classification of maximal subgroups of GL_2(F_l)](../mod-l-and-l-adic-classification/dickson-maximal-subgroups-of-gl2-fl.md)
- [Serre's local inertia description and l-adic surjectivity criterion](../mod-l-and-l-adic-classification/serre-local-inertia-and-surjectivity-criterion.md)

## Sources

- Jean-Pierre Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*, Inventiones Mathematicae 15 (1972), no. 4, 259–331, Théorème 2, <https://doi.org/10.1007/BF01405086>.
- Jean-Pierre Serre, *Abelian $\ell$-adic Representations and Elliptic Curves*, 2nd ed., A K Peters, 1998, Chapter IV, <https://doi.org/10.1201/9781439863862>.
