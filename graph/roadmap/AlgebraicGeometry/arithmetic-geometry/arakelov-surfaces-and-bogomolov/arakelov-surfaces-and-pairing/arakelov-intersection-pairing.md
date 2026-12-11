# Arakelov intersection pairing on an arithmetic surface

For two Arakelov divisors on a regular arithmetic surface $\mathcal{X}/\mathcal{O}_K$ with no common finite component, the Arakelov intersection pairing sums finite local intersection lengths weighted by $\log N(\mathfrak{p})$ and archimedean Arakelov–Green function evaluations across all complex embeddings.

**Definition (Arakelov intersection pairing).** Let $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ be a regular arithmetic surface of generic genus $g \ge 1$, and let $D_1 = D_{1,\mathrm{fin}} + \sum_\sigma \lambda_{1,\sigma} F_\sigma$ and $D_2 = D_{2,\mathrm{fin}} + \sum_\sigma \lambda_{2,\sigma} F_\sigma$ be Arakelov divisors whose finite parts share no irreducible component. The **Arakelov intersection number** $(D_1 \cdot D_2)_{\mathrm{Ar}} \in \mathbb{R}$ is defined by

$$
(D_1 \cdot D_2)_{\mathrm{Ar}} := (D_{1,\mathrm{fin}} \cdot D_{2,\mathrm{fin}})_{\mathrm{fin}} + (D_1 \cdot D_2)_\infty,
$$

where:

1. **Finite contribution:** for each closed point $x \in \mathcal{X}$ lying over a maximal ideal $\mathfrak{p} \subset \mathcal{O}_K$, if $D_{1,\mathrm{fin}}$ and $D_{2,\mathrm{fin}}$ have local equations $f_1, f_2 \in \mathcal{O}_{\mathcal{X}, x}$ at $x$, the local intersection multiplicity is $i_x(D_{1,\mathrm{fin}}, D_{2,\mathrm{fin}}) = \operatorname{length}_{\mathcal{O}_{\mathcal{X}, x}}(\mathcal{O}_{\mathcal{X}, x} / (f_1, f_2))$ (extended bilinearly), and

$$
(D_{1,\mathrm{fin}} \cdot D_{2,\mathrm{fin}})_{\mathrm{fin}} := \sum_{x \in |\mathcal{X}|} i_x(D_{1,\mathrm{fin}}, D_{2,\mathrm{fin}}) \cdot \log \#\kappa(x).
$$

2. **Archimedean contribution:** letting $D_{i,\sigma} = \sum_P n_{i,P} P$ be the restriction of $D_{i,\mathrm{fin}}$ to $X_\sigma$ (with disjoint supports),

$$
(D_1 \cdot D_2)_\infty := -\sum_{\sigma \colon K \hookrightarrow \mathbb{C}} g_\sigma(D_{1,\sigma}, D_{2,\sigma}) + \sum_{\sigma \colon K \hookrightarrow \mathbb{C}} \bigl(\lambda_{1,\sigma} \deg(D_{2,\sigma}) + \lambda_{2,\sigma} \deg(D_{1,\sigma})\bigr),
$$

where $g_\sigma(D_{1,\sigma}, D_{2,\sigma}) = \sum_{P, Q} n_{1,P} n_{2,Q} \, \mathrm{gr}_{X_\sigma}(P, Q)$ with the Arakelov–Green function convention $\mathrm{gr}_{X_\sigma}(z, w) = \log |z - w| + O(1)$ as $z \to w$ (so $-\mathrm{gr}_{X_\sigma}(z, w) \to +\infty$ on the diagonal, matching Lang's sign convention $-\log G_\sigma$).

The pairing is symmetric and bilinear on pairs of Arakelov divisors with disjoint finite supports; for vertical fibers $F_\sigma$, $(F_\sigma \cdot D)_{\mathrm{Ar}} = \deg(D|_{X_K})$ and $(F_\sigma \cdot F_\tau)_{\mathrm{Ar}} = 0$.

## Depends on

- [Admissible Hermitian line bundles and Arakelov divisors on an arithmetic surface](admissible-hermitian-line-bundle-on-arithmetic-surface.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)

## Proof depends on

- [Admissible Hermitian line bundles and Arakelov divisors on an arithmetic surface](admissible-hermitian-line-bundle-on-arithmetic-surface.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-green-function.md)

## Sources

- Suren Ju. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Math. USSR Izvestiya 8 (1974), no. 6, 1167–1180, §2–§3, <https://doi.org/10.1070/IM1974v008n06ABEH002141>.
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988, Chapter III, §1–§2, <https://doi.org/10.1007/978-1-4612-1031-3>.
