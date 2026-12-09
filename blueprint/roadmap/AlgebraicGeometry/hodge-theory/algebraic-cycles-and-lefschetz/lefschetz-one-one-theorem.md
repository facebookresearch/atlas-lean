# Lefschetz $(1,1)$ theorem

On any compact Kähler manifold $X$, the image of the first Chern class $c_1 : \mathrm{Pic}(X) \to H^2(X, \mathbb{Z})$ equals the group $\mathrm{Hdg}^2(X, \mathbb{Z})$ of integral $(1,1)$-classes; for smooth complex projective varieties, this proves the integral Hodge conjecture in codimension $1$.

Let $X$ be a compact connected Kähler manifold of complex dimension $n \ge 0$. From the exponential sheaf sequence, the Néron–Severi group $\mathrm{NS}(X) := \operatorname{im}(c_1 : \mathrm{Pic}(X) \to H^2(X, \mathbb{Z})) \cong \mathrm{Pic}(X) / \mathrm{Pic}^0(X)$ equals $\ker(j : H^2(X, \mathbb{Z}) \to H^2(X, \mathcal{O}_X))$.

Under the Hodge decomposition $H^2(X, \mathbb{C}) = H^{2,0}(X) \oplus H^{1,1}(X) \oplus H^{0,2}(X)$ and the Dolbeault identification $H^2(X, \mathcal{O}_X) \cong H^{0,2}(X)$, the map $j : H^2(X, \mathbb{Z}) \to H^2(X, \mathcal{O}_X)$ coincides with the composite

$$H^2(X, \mathbb{Z}) \xrightarrow{\;\mathrm{can}\;} H^2(X, \mathbb{C}) \xrightarrow{\;\Pi^{0,2}\;} H^{0,2}(X).$$

Because every class $\alpha \in H^2(X, \mathbb{Z})$ maps to a real class in $H^2(X, \mathbb{C})$, its $(2,0)$-component is the complex conjugate of its $(0,2)$-component: $\Pi^{2,0}(\alpha_{\mathbb{C}}) = \overline{\Pi^{0,2}(\alpha_{\mathbb{C}})}$. Therefore $j(\alpha) = 0$ if and only if $\alpha_{\mathbb{C}} \in H^{1,1}(X)$, establishing the **Lefschetz $(1,1)$ theorem**:

$$\mathrm{NS}(X) = \operatorname{im}\bigl(c_1 : \mathrm{Pic}(X) \to H^2(X, \mathbb{Z})\bigr) = \mathrm{Hdg}^2(X, \mathbb{Z}) = \{\alpha \in H^2(X, \mathbb{Z}) : \alpha_{\mathbb{C}} \in H^{1,1}(X)\}.$$

When $X$ is a smooth complex projective variety, every holomorphic line bundle is algebraic (by GAGA) and isomorphic to $\mathcal{O}_X(D)$ for a Cartier divisor $D$, so the integral cycle class map $\mathrm{cl} : \mathrm{CH}^1(X) \to \mathrm{Hdg}^2(X, \mathbb{Z})$ is surjective. The **Picard number** $\rho(X) = \operatorname{rank}_{\mathbb{Z}} \mathrm{NS}(X)$ satisfies $0 \le \rho(X) \le h^{1,1}(X)$ (and $\rho(X) \ge 1$ when $X$ is projective of dimension $n \ge 1$).

## Depends on

- [Exponential sheaf sequence and the first Chern class](exponential-sheaf-sequence-and-first-chern-class.md)
- [Integral cycle class map and Hodge classes](integral-cycle-class-map-and-hodge-classes.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)

## Proof depends on

- [Exponential sheaf sequence and the first Chern class](exponential-sheaf-sequence-and-first-chern-class.md)
- [Integral cycle class map and Hodge classes](integral-cycle-class-map-and-hodge-classes.md)
- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)

## Sources

- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 1, §2, p. 163.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §7.2.1, Theorem 7.2.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §3.3, Proposition 3.3.2.
