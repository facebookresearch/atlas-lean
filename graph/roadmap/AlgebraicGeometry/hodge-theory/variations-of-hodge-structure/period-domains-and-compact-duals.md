# Period domains and compact duals

A period domain $D = G_{\mathbb{R}}/V$ classifies polarized Hodge structures of weight $k$ with fixed Hodge numbers on a polarized lattice $(H_{\mathbb{Z}}, Q)$; it sits as an open $G_{\mathbb{R}}$-orbit inside the projective flag variety $\check{D} = G_{\mathbb{C}}/P$ and carries a canonical horizontal tangent subbundle $T_h D$.

Fix a weight $k \in \mathbb{Z}$, a finite-rank free abelian group $H_{\mathbb{Z}}$ equipped with a nondegenerate $(-1)^k$-symmetric bilinear form $Q : H_{\mathbb{Z}} \times H_{\mathbb{Z}} \to \mathbb{Z}$, and nonnegative integers $\{h^{p,q}\}_{p+q=k}$ with $h^{p,q} = h^{q,p}$ and $\sum_{p+q=k} h^{p,q} = \operatorname{rank}(H_{\mathbb{Z}})$. Set $f^p = \sum_{r \ge p} h^{r, k-r}$ and $H_R = H_{\mathbb{Z}} \otimes_{\mathbb{Z}} R$ for $R \in \{\mathbb{Q}, \mathbb{R}, \mathbb{C}\}$.

1. **Compact dual $\check{D}$.** The **compact dual** $\check{D}$ is the smooth complex projective subvariety of the flag variety $\mathrm{Flag}(f^\bullet, H_{\mathbb{C}})$ parameterizing decreasing filtrations $F^\bullet$ with $\dim_{\mathbb{C}} F^p = f^p$ satisfying the first Hodge–Riemann relation:

$$\check{D} = \bigl\{F^\bullet \in \mathrm{Flag}(f^\bullet, H_{\mathbb{C}}) : Q(F^p, F^{k-p+1}) = 0 \text{ for all } p \in \mathbb{Z}\bigr\}.$$

The complex Lie group $G_{\mathbb{C}} = \operatorname{Aut}(H_{\mathbb{C}}, Q)$ acts transitively on $\check{D}$, so $\check{D} \cong G_{\mathbb{C}} / P$ for a parabolic subgroup $P \subset G_{\mathbb{C}}$.
2. **Period domain $D$.** The **period domain** (Griffiths classifying space) $D \subset \check{D}$ is the open complex submanifold parameterizing filtrations $F^\bullet \in \check{D}$ that satisfy the second Hodge–Riemann relation ($Q(C_{F} u, \bar u) > 0$ for all $u \ne 0$, where $C_F$ is the Weil operator of the opposed decomposition $H^{p,q} = F^p \cap \overline{F^q}$). The real Lie group $G_{\mathbb{R}} = \operatorname{Aut}(H_{\mathbb{R}}, Q)$ acts transitively on $D$ with compact isotropy subgroup $V = G_{\mathbb{R}} \cap P$, giving

$$D \cong G_{\mathbb{R}} / V.$$

Explicitly, when $k = 2m + 1$ is odd, $G_{\mathbb{R}} \cong \mathrm{Sp}(2g, \mathbb{R})$ and $V \cong \prod_{p > m} \mathrm{U}(h^{p,k-p})$; when $k = 2m$ is even, $G_{\mathbb{R}} \cong \mathrm{O}(a, b)$ with $a = \sum_{p \equiv m \pmod 2} h^{p,2m-p}$, $b = \sum_{p \equiv m+1 \pmod 2} h^{p,2m-p}$, and $V \cong \mathrm{O}(h^{m,m}) \times \prod_{p > m} \mathrm{U}(h^{p,2m-p})$.
3. **Horizontal distribution.** Under $T_{F^\bullet} \check{D} \cong \mathfrak{g}_{\mathbb{C}} / F^0 \mathfrak{g}_{\mathbb{C}}$, where $F^r \mathfrak{g}_{\mathbb{C}} = \{X \in \mathfrak{g}_{\mathbb{C}} : X(F^p) \subseteq F^{p+r} \text{ for all } p\}$, the **horizontal tangent subbundle** $T_h D \subset T D$ is the $G_{\mathbb{R}}$-invariant holomorphic subbundle with fiber $F^{-1} \mathfrak{g}_{\mathbb{C}} / F^0 \mathfrak{g}_{\mathbb{C}}$.

## Depends on

- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)

## Proof depends on

- [Polarized Hodge structures](../kahler-hodge-theory/polarized-hodge-structures.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)

## Sources

- P. A. Griffiths, *Periods of integrals on algebraic manifolds, I*, [Amer. J. Math. 90 (1968), 568–626](https://doi.org/10.2307/2373545), §2–§3, Proposition 2.13.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §4.3–§4.4, Theorem 4.3.6 and §4.4.1.
- W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*, [Invent. Math. 22 (1973), 211–319](https://doi.org/10.1007/BF01389674), §3, pp. 222–225.
