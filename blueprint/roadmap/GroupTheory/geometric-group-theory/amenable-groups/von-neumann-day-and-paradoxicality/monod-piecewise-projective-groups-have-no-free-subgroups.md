# Monod's piecewise projective groups contain no non-abelian free subgroup

For any two elements $f, g$ of Monod's piecewise projective group $H$, either $\langle f, g \rangle$ is metabelian or it contains $\mathbb{Z}^2$; consequently $H$ and every subgroup $H(A)$ contain no non-abelian free subgroup.

**Theorem (Monod, 2013).** Let $H = H(\mathbb{R}) \le \mathrm{Homeo}^+(\mathbb{R})$ be Monod's group of piecewise projective homeomorphisms of $\mathbb{R}$.

1. For every pair of elements $f, g \in H$, either the subgroup $\langle f, g \rangle$ is metabelian or $\langle f, g \rangle$ contains a subgroup isomorphic to $\mathbb{Z}^2$.
2. In particular, $H$ contains no subgroup isomorphic to the non-abelian free group $F_2$; hence $H(A)$ contains no non-abelian free subgroup for every subring $A \le \mathbb{R}$.

**Proof outline** (Monod, proof of Theorem 14, following Brin–Squier). The affine stabilizers of points in $\mathrm{PSL}_2(\mathbb{R})$ are solvable of derived length $2$ (metabelian), so if $f, g \in H$ share a fixed point $p \in \mathbb{P}^1(\mathbb{R})$, every element of the second derived subgroup $\langle f, g \rangle''$ acts trivially on a neighborhood of $p$ (Monod Lemma 13). Suppose $\langle f, g \rangle$ is not metabelian, so $\langle f, g \rangle''$ contains a nontrivial element $w$. Applying the germ-vanishing lemma at all endpoints of connected components of $\mathrm{supp}(f) \cup \mathrm{supp}(g)$ shows that the closure of $\mathrm{supp}(w)$ lies in $\mathrm{supp}(f) \cup \mathrm{supp}(g)$. Choosing a nontrivial $w_1 \in \langle f, g \rangle''$ whose support intersects the minimal number of components of $\mathrm{supp}(f) \cup \mathrm{supp}(g)$, the Brin–Squier displacement argument produces $h \in \langle f, g \rangle$ moving $\mathrm{supp}(w_1)$ completely off itself. Then $w_1$ and $w_2 = h w_1 h^{-1}$ have disjoint nonempty supports, so they commute and generate $\mathbb{Z}^2$.

## Depends on

- [Monod's groups of piecewise projective homeomorphisms](monod-piecewise-projective-homeomorphism-groups.md)
- [Free group](../../../free-groups/free-group.md)
- [Subgroup](../../../group-basics/subgroup.md)

## Proof depends on

- [Monod's groups of piecewise projective homeomorphisms](monod-piecewise-projective-homeomorphism-groups.md)
- [Abelian group](../../../group-basics/abelian-group.md)

## Sources

- Nicolas Monod, *Groups of piecewise projective homeomorphisms*, Proc. Natl. Acad. Sci. USA 110 (2013), no. 12, 4524–4527, [DOI 10.1073/pnas.1218426110](https://doi.org/10.1073/pnas.1218426110); [arXiv:1209.5229v2](https://arxiv.org/abs/1209.5229v2), Theorem 2, Lemma 13, and Theorem 14.
