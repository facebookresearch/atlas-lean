# Frölicher $E_1$-degeneration and the $\partial\bar\partial$-lemma

On any compact Kähler manifold $X$, the Hodge-to-de Rham (Frölicher) spectral sequence degenerates at $E_1$, and any $d$-closed form that is $d$-, $\partial$-, or $\bar\partial$-exact lies in $\operatorname{im}(\partial\bar\partial)$.

Let $X$ be a compact connected Kähler manifold of complex dimension $n \ge 0$.

1. **Frölicher spectral sequence degeneration.** Filter the holomorphic de Rham complex $\Omega^\bullet_X$ by the brutal (bête) filtration $F^p \Omega^\bullet_X = \Omega^{\ge p}_X$ (equivalently, filter the Dolbeault double complex $(\mathcal{A}^{\bullet,\bullet}(X), \partial, \bar\partial)$ by holomorphic degree). The resulting Frölicher spectral sequence

$$E_1^{p,q} = H^q(X, \Omega^p_X) \cong H^{p,q}_{\bar\partial}(X) \Longrightarrow \mathbb{H}^{p+q}(X, \Omega^\bullet_X) \cong H^{p+q}(X, \mathbb{C})$$

degenerates at $E_1$: every differential $d_r : E_r^{p,q} \to E_r^{p+r, q-r+1}$ ($r \ge 1$) vanishes, because each $E_\infty^{p,q}$ is a subquotient of the finite-dimensional space $E_1^{p,q}$ and the Hodge decomposition gives $\sum_{p+q=k} \dim_{\mathbb{C}} E_1^{p,q} = \sum_{p+q=k} h^{p,q}(X) = b_k(X) = \sum_{p+q=k} \dim_{\mathbb{C}} E_\infty^{p,q}$, forcing $\dim_{\mathbb{C}} E_\infty^{p,q} = \dim_{\mathbb{C}} E_1^{p,q}$ for all $(p, q)$.

2. **The $\partial\bar\partial$-lemma.** Let $\alpha \in \mathcal{A}^{p,q}(X)$ be a smooth $(p,q)$-form with $d\alpha = 0$ (equivalently $\partial\alpha = 0$ and $\bar\partial\alpha = 0$). Then the following four conditions are equivalent:

- $\alpha \in \operatorname{im}(d)$;
- $\alpha \in \operatorname{im}(\partial)$;
- $\alpha \in \operatorname{im}(\bar\partial)$;
- $\alpha \in \operatorname{im}(\partial\bar\partial)$ (there exists $\beta \in \mathcal{A}^{p-1,q-1}(X)$ such that $\alpha = \partial\bar\partial \beta$).

In particular, every real $d$-exact $(1,1)$-form on $X$ equals $i\partial\bar\partial f$ for a smooth real function $f \in C^\infty(X, \mathbb{R})$, unique up to an additive constant on each connected component.

## Depends on

- [Hodge decomposition on compact Kähler manifolds](hodge-decomposition-on-compact-kahler-manifolds.md)
- [Equality of Laplacians on Kähler manifolds](equality-of-kahler-laplacians.md)
- [Hermitian Laplacians and the Dolbeault Hodge theorem](hermitian-laplacians-and-dolbeault-hodge-theorem.md)

## Proof depends on

- [Hodge decomposition on compact Kähler manifolds](hodge-decomposition-on-compact-kahler-manifolds.md)
- [Equality of Laplacians on Kähler manifolds](equality-of-kahler-laplacians.md)
- [Hermitian Laplacians and the Dolbeault Hodge theorem](hermitian-laplacians-and-dolbeault-hodge-theorem.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §6.1.3 and §8.3.3, Proposition 6.17 and Corollary 8.29.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.2, Corollary 3.2.10 and Remark 3.2.15.
- P. Deligne, P. Griffiths, J. Morgan, and D. Sullivan, *Real homotopy theory of Kähler manifolds*, [Invent. Math. 29 (1975), 245–274](https://doi.org/10.1007/BF01389853), §5, Lemma 5.11.
