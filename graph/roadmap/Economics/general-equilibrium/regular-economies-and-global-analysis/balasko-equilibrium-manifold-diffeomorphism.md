# Balasko's Equilibrium Manifold Diffeomorphism Theorem

The set of all pairs of a price system and an endowment profile that are in equilibrium is a smooth manifold globally diffeomorphic to a Euclidean space. All the complexity of multiple equilibria therefore sits in the projection from this manifold to the space of economies, not in the manifold itself.

## Statement

Let $f_1, \dots, f_m$ be demand functions as in [smooth regular exchange economy](smooth-regular-exchange-economy.md) that are moreover of class $C^r$ for some $r \ge 1$. Let

$$
\Omega^{+} = \{(p, \omega) \in S \times (\mathbb{R}^\ell)^m : p \cdot \omega_i > 0 \text{ for } i = 1, \dots, m\},
$$

an open subset of $S \times \mathbb{R}^{\ell m}$, and define the equilibrium set

$$
\mathcal{E}^{+} = \Bigl\{(p, \omega) \in \Omega^{+} : \sum_{i=1}^m f_i(p, p \cdot \omega_i) = \sum_{i=1}^m \omega_i\Bigr\}.
$$

Then $\mathcal{E}^{+}$ is a closed $C^r$ submanifold of $\Omega^{+}$ of dimension $\ell m$, and it is $C^r$-diffeomorphic to $\mathbb{R}^{\ell m}$. Explicitly, the map

$$
(p, \omega) \mapsto \bigl(p,\ p \cdot \omega_m,\ \omega_1, \dots, \omega_{m-1}\bigr)
$$

is a $C^r$ diffeomorphism from $\mathcal{E}^{+}$ onto $\{(p, w, \omega_1, \dots, \omega_{m-1}) \in S \times (0, \infty) \times (\mathbb{R}^\ell)^{m-1} : p \cdot \omega_i > 0 \text{ for } i < m\}$, and the latter is $C^r$-diffeomorphic to $\mathbb{R}^{\ell m}$. The equilibrium set $\mathcal{E}$ of economies with strictly positive endowments is the open subset $\mathcal{E}^{+} \cap \bigl(S \times (\mathbb{R}^\ell_{++})^m\bigr)$.

## Depends on

- [Smooth Regular Exchange Economy](smooth-regular-exchange-economy.md)

## Proof depends on

- [Smooth Regular Exchange Economy](smooth-regular-exchange-economy.md)
- [Walras's Law for Excess Demand](../dot-product-excess-demand-eq-zero.md)

## Expansion

1. *Inverse map.* Given $(p, w, \omega_1, \dots, \omega_{m-1})$ in the target, put $w_i = p \cdot \omega_i$ for $i < m$, $w_m = w$, and

    $$
    \omega_m = \sum_{i=1}^m f_i(p, w_i) - \sum_{i=1}^{m-1} \omega_i .
    $$

2. *Income consistency.* Walras's law for each consumer gives $p \cdot \omega_m = \sum_{i=1}^m w_i - \sum_{i < m} w_i = w_m > 0$, so the reconstructed point lies in $\mathcal{E}^{+}$; the two maps are mutually inverse and $C^r$. In particular $\mathcal{E}^{+}$ is the graph of a $C^r$ map, hence a closed $C^r$ submanifold of dimension $(\ell - 1) + 1 + \ell (m - 1) = \ell m$.
3. *Euclidean model.* Each half-space $\{\omega_i : p \cdot \omega_i > 0\}$ is identified with $(0, \infty) \times \mathbb{R}^{\ell - 1}$ by $\omega_i \mapsto \bigl(p \cdot \omega_i,\ (\omega_i^1, \dots, \omega_i^{\ell-1})\bigr)$, which is a $C^\infty$ diffeomorphism depending smoothly on $p$ because $p^\ell > 0$. Combined with $S \cong \mathbb{R}^{\ell - 1}$ and $(0, \infty) \cong \mathbb{R}$, the target becomes $\mathbb{R}^{(\ell - 1) + 1 + (m - 1)\ell} = \mathbb{R}^{\ell m}$.

## Sources

- Yves Balasko, "Some results on uniqueness and on stability of equilibrium in general equilibrium theory", *Journal of Mathematical Economics* 2(2):95–118, 1975, [doi:10.1016/0304-4068(75)90017-8](https://doi.org/10.1016/0304-4068(75)90017-8).
- Yves Balasko, "The Graph of the Walras Correspondence", *Econometrica* 43(5/6):907–912, 1975, [doi:10.2307/1911333](https://doi.org/10.2307/1911333).
