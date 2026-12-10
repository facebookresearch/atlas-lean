# Equality of homological and numerical equivalence from the standard conjectures

For a smooth complex projective variety $X$ satisfying the Lefschetz standard conjecture $B(X)$, homological and numerical equivalence coincide on $\mathrm{CH}^*(X)_{\mathbb{Q}}$ (conjecture $D(X)$ holds), and the intersection pairing on $A^*_{\mathrm{hom}}(X)$ is nondegenerate.

Let $X$ be a smooth connected complex projective variety of complex dimension $n \ge 0$ with ample hyperplane class $h = c_1(\mathcal{O}_X(1))$. Assume that $X$ satisfies Grothendieck's Lefschetz standard conjecture $B(X)$ (so that the Lefschetz involution $\star_L$ and primitive-decomposition projectors on $H^*(X, \mathbb{Q})$ are algebraic correspondences).

1. **Non-degeneracy on algebraic classes.** Because $\star_L$ is algebraic, it preserves the subspace $A^*_{\mathrm{hom}}(X) = \bigoplus_{p=0}^n A^p_{\mathrm{hom}}(X) \subseteq H^{2*}(X, \mathbb{Q})$ and sends $A^p_{\mathrm{hom}}(X)$ to $A^{n-p}_{\mathrm{hom}}(X)$. For every nonzero $\alpha \in A^p_{\mathrm{hom}}(X)$, decompose $\alpha = \sum_{r \ge \max(0, 2p-n)} L^r \alpha_r$ with $\alpha_r \in P^{p-r}_{\mathrm{alg}}(X)$ (each $\alpha_r$ is algebraic by $B(X)$). By the Hodge-type standard conjecture $\mathrm{Hdg}(X)$ (which holds unconditionally over $\mathbb{C}$), the algebraic class $\beta = \sum_r (-1)^{p-r} L^{n-2p+r} \alpha_r \in A^{n-p}_{\mathrm{hom}}(X)$ satisfies

$$\deg(\alpha \cup \beta) = \sum_r (-1)^{p-r} \deg\bigl(L^{n-2(p-r)} \alpha_r \cup \alpha_r\bigr) > 0.$$

2. **Conjecture $D(X)$.** Consequently, any cycle $Z \in \mathrm{CH}^p(X)_{\mathbb{Q}}$ whose homological class $\alpha = \mathrm{cl}_{\mathbb{Q}}(Z)$ is nonzero has $\deg(Z \cdot W) \ne 0$ for an algebraic cycle $W \in \mathrm{CH}^{n-p}(X)_{\mathbb{Q}}$ representing $\beta$. Thus homological equivalence coincides with numerical equivalence on $\mathrm{CH}^p(X)_{\mathbb{Q}}$ for every $0 \le p \le n$, and the induced intersection pairing $A^p_{\mathrm{hom}}(X) \times A^{n-p}_{\mathrm{hom}}(X) \to \mathbb{Q}$ is nondegenerate.

## Depends on

- [Grothendieck standard conjectures on algebraic cycles](grothendieck-standard-conjectures.md)
- [Hodge-type standard conjecture in characteristic zero and known cases of $B(X)$](hodge-standard-conjecture-in-char-zero.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)

## Proof depends on

- [Grothendieck standard conjectures on algebraic cycles](grothendieck-standard-conjectures.md)
- [Hodge-type standard conjecture in characteristic zero and known cases of $B(X)$](hodge-standard-conjecture-in-char-zero.md)
- [Hard Lefschetz theorem for compact Kähler manifolds](../kahler-hodge-theory/hard-lefschetz-theorem-for-kahler-manifolds.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)

## Sources

- S. L. Kleiman, *The standard conjectures*, in *Motives* (Seattle, WA, 1991), [Proc. Sympos. Pure Math. 55, Part 1, AMS, 1994, pp. 3–20](https://doi.org/10.1090/pspum/055.1/1265519), §5, Proposition 5.1.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, II*](https://doi.org/10.1017/CBO9780511615177), Cambridge Studies in Advanced Mathematics 77, Cambridge University Press, 2003, §11.3.1, Proposition 11.31.
- U. Jannsen, *Motives, numerical equivalence, and semi-simplicity*, [Invent. Math. 107 (1992), 447–452](https://doi.org/10.1007/BF01231898), §1.
