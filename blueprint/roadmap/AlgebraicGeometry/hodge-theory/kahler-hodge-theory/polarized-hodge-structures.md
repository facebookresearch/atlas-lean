# Polarized Hodge structures

A polarization of a pure integral or rational Hodge structure $(H, F^\bullet)$ of weight $k$ is a $(-1)^k$-symmetric bilinear form $Q$ satisfying the Hodge–Riemann bilinear relations, making the category of polarizable rational Hodge structures of weight $k$ semisimple.

Let $R \in \{\mathbb{Z}, \mathbb{Q}, \mathbb{R}\}$, and let $(H_R, F^\bullet)$ be a pure $R$-Hodge structure of weight $k \in \mathbb{Z}$ (a finitely generated $R$-module $H_R$ together with a pure Hodge decomposition $H_{\mathbb{C}} = H_R \otimes_R \mathbb{C} = \bigoplus_{p+q=k} H^{p,q}$ with $\overline{H^{p,q}} = H^{q,p}$, equivalently an opposed decreasing filtration $F^p H_{\mathbb{C}} = \bigoplus_{r \ge p} H^{r,k-r}$). Let $C \in \operatorname{GL}(H_{\mathbb{C}})$ denote the **Weil operator** acting on $H^{p,q}$ as $i^{p-q}$.

A **polarization** on $(H_R, F^\bullet)$ is a bilinear form $Q : H_R \times H_R \to R$ (equivalently a morphism of Hodge structures $Q : H_R \otimes H_R \to R(-k)$) that is symmetric for $k$ even and skew-symmetric for $k$ odd, whose $\mathbb{C}$-bilinear extension to $H_{\mathbb{C}}$ satisfies:

1. $Q(H^{p,q}, H^{p',q'}) = 0$ whenever $(p', q') \ne (q, p)$ (equivalently, $Q(F^p, F^{k-p+1}) = 0$ for all $p \in \mathbb{Z}$).
2. The Hermitian form $h(u, v) = Q(Cu, \bar v)$ is positive definite on $H_{\mathbb{C}}$ (equivalently, $i^{p-q} Q(u, \bar u) > 0$ for every $u \in H^{p,q} \setminus \{0\}$).

Every Hodge substructure $W \subseteq H$ of a polarized rational Hodge structure $(H_{\mathbb{Q}}, F^\bullet, Q)$ has an orthogonal complement $W^\perp = \{v \in H_{\mathbb{Q}} : Q(W, v) = 0\}$ that is also a polarized Hodge substructure with $H_{\mathbb{Q}} = W \oplus W^\perp$; hence the category of polarizable rational Hodge structures of weight $k$ is abelian and semisimple. For a smooth complex projective variety $X$ of dimension $n$ with hyperplane class $[\omega] = c_1(\mathcal{O}_X(1)) \in H^2(X, \mathbb{Z})$, the Hodge–Riemann bilinear relations equip every primitive cohomology group $P^k(X, \mathbb{Z})/\mathrm{tors}$ ($0 \le k \le n$) with a polarization $Q_k$.

## Depends on

- [Hodge–Riemann bilinear relations](hodge-riemann-bilinear-relations.md)
- [Pure Hodge Structure](../../../Geometry/not-yet-classified/rational-hodge-structures/pure-hodge-structure.md)

## Proof depends on

- [Hodge–Riemann bilinear relations](hodge-riemann-bilinear-relations.md)
- [Pure Hodge Structure](../../../Geometry/not-yet-classified/rational-hodge-structures/pure-hodge-structure.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §7.1.2, Definition 7.12 and Lemma 7.26.
- C. A. M. Peters and J. H. M. Steenbrink, [*Mixed Hodge Structures*](https://doi.org/10.1007/978-3-540-77017-6), Ergebnisse der Mathematik 52, Springer, 2008, §2.1, Definition 2.9 and Lemma 2.11.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §3.1, Definition 3.1.3.
