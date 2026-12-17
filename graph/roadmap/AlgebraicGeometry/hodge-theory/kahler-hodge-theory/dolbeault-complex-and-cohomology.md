# Dolbeault complex and cohomology

On a complex manifold $X$, the $(p,q)$-type decomposition of smooth complex differential forms splits the exterior derivative as $d = \partial + \bar\partial$, whose $\bar\partial$-cohomology computes the sheaf cohomology $H^q(X, \Omega^p_X)$ of holomorphic $p$-forms.

Let $X$ be a complex manifold of complex dimension $n \ge 0$. The complexified cotangent bundle splits into $+i$- and $-i$-eigenbundles of $J^*$ as $T^*_{\mathbb{C}} X = T^{*1,0} X \oplus T^{*0,1} X$, inducing the bidegree decomposition of smooth complex $k$-forms

$$\mathcal{A}^k(X) = \bigoplus_{p+q=k} \mathcal{A}^{p,q}(X), \qquad \mathcal{A}^{p,q}(X) = \Gamma\!\left(X, \bigwedge^p T^{*1,0} X \otimes_{\mathbb{C}} \bigwedge^q T^{*0,1} X\right),$$

with $\mathcal{A}^{p,q}(X) = 0$ unless $0 \le p, q \le n$. Because $J$ is integrable, $d(\mathcal{A}^{p,q}(X)) \subseteq \mathcal{A}^{p+1,q}(X) \oplus \mathcal{A}^{p,q+1}(X)$, so $d = \partial + \bar\partial$ with $\partial : \mathcal{A}^{p,q}(X) \to \mathcal{A}^{p+1,q}(X)$ and $\bar\partial : \mathcal{A}^{p,q}(X) \to \mathcal{A}^{p,q+1}(X)$ satisfying

$$\partial^2 = 0, \qquad \bar\partial^2 = 0, \qquad \partial\bar\partial + \bar\partial\partial = 0.$$

For each $0 \le p, q \le n$, the **Dolbeault cohomology group** of bidegree $(p,q)$ is

$$H^{p,q}_{\bar\partial}(X) = \frac{\ker\bigl(\bar\partial : \mathcal{A}^{p,q}(X) \to \mathcal{A}^{p,q+1}(X)\bigr)}{\operatorname{im}\bigl(\bar\partial : \mathcal{A}^{p,q-1}(X) \to \mathcal{A}^{p,q}(X)\bigr)},$$

with the convention $\mathcal{A}^{p,-1}(X) = \mathcal{A}^{p,n+1}(X) = 0$. By the $\bar\partial$-Poincaré lemma on polydisks, the sheaves $\mathcal{A}^{p,\bullet}_X$ form a fine resolution of the sheaf $\Omega^p_X$ of holomorphic $p$-forms, yielding the **Dolbeault isomorphism**

$$H^{p,q}_{\bar\partial}(X) \xrightarrow{\;\sim\;} H^q(X, \Omega^p_X).$$

## Depends on

- [Hermitian and Kähler manifolds](hermitian-and-kahler-manifolds.md)
- [De Rham complex and de Rham cohomology](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)

## Proof depends on

- [Hermitian and Kähler manifolds](hermitian-and-kahler-manifolds.md)
- [De Rham complex and de Rham cohomology](../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/compactly-supported-forms-and-duality/de-rham-cohomology/de-rham-complex-and-cohomology.md)

## Sources

- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §2.2.2 and §4.3.2, Theorem 4.30.
- D. Huybrechts, [*Complex Geometry: An Introduction*](https://doi.org/10.1007/b137952), Universitext, Springer, 2005, §1.3 and §2.6, Corollary 2.6.21.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 0, §2 and §3, pp. 23–45.
