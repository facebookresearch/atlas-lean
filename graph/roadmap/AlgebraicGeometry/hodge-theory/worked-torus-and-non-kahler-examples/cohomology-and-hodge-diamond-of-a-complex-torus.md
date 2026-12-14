# Cohomology and Hodge diamond of a complex torus

On any $n$-dimensional complex torus $T = \mathbb{C}^n / \Lambda$, the translation-invariant constant-coefficient $(p,q)$-forms are precisely the harmonic forms for any flat Kähler metric, yielding $H^{p,q}(T) \cong \bigwedge^p (\mathbb{C}^n)^* \otimes \bigwedge^q \overline{(\mathbb{C}^n)^*}$, $h^{p,q}(T) = \binom{n}{p}\binom{n}{q}$, and $b_k(T) = \binom{2n}{k}$.

Let $n \ge 0$ and let $\Lambda \subset \mathbb{C}^n$ be a discrete $\mathbb{Z}$-lattice of real rank $2n$ (spanning $\mathbb{C}^n$ over $\mathbb{R}$), so that $T = \mathbb{C}^n / \Lambda$ is a compact connected complex manifold of complex dimension $n$. Equip $T$ with the flat Kähler metric $h = \sum_{j=1}^n dz_j \otimes d\bar z_j$ descending from the standard Euclidean Hermitian metric on $\mathbb{C}^n$ (whose Kähler form $\omega = \frac{i}{2}\sum_{j=1}^n dz_j \wedge d\bar z_j$ has constant coefficients, hence $d\omega = 0$).

1. **Harmonic forms are constant-coefficient.** Writing any smooth $(p,q)$-form as $\alpha = \sum_{|I|=p, |J|=q} f_{I,J}(z)\, dz_I \wedge d\bar z_J$ with $f_{I,J} \in C^\infty(T, \mathbb{C})$, the flat Laplacian acts componentwise by $\Delta_d \alpha = \sum_{I,J} (\Delta_{\mathbb{R}^{2n}} f_{I,J})\, dz_I \wedge d\bar z_J$. By integration by parts on the compact torus $T$, $\Delta_{\mathbb{R}^{2n}} f = 0$ if and only if $f$ is constant.
2. **Hodge decomposition and Hodge numbers.** Therefore $\mathcal{H}^{p,q}(T)$ is spanned by the constant basis forms $dz_I \wedge d\bar z_J$ ($1 \le i_1 < \cdots < i_p \le n$, $1 \le j_1 < \cdots < j_q \le n$), giving canonical isomorphisms

$$H^{p,q}(T) \cong \bigwedge^p (\mathbb{C}^n)^* \otimes_{\mathbb{C}} \bigwedge^q \overline{(\mathbb{C}^n)^*}, \qquad H^k(T, \mathbb{Z}) \cong \bigwedge^k \operatorname{Hom}_{\mathbb{Z}}(\Lambda, \mathbb{Z}),$$

with Hodge numbers and Betti numbers

$$h^{p,q}(T) = \binom{n}{p}\binom{n}{q}, \qquad b_k(T) = \sum_{p+q=k} \binom{n}{p}\binom{n}{q} = \binom{2n}{k} \qquad (0 \le p, q \le n,\; 0 \le k \le 2n).$$

## Depends on

- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Rank eq two mul finrank complex](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/complex-tori-of-any-dimension/rank-eq-two-mul-finrank-complex.md)
- [The Riemann form](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form.md)

## Proof depends on

- [Hodge decomposition on compact Kähler manifolds](../kahler-hodge-theory/hodge-decomposition-on-compact-kahler-manifolds.md)
- [Equality of Laplacians on Kähler manifolds](../kahler-hodge-theory/equality-of-kahler-laplacians.md)
- [Rank eq two mul finrank complex](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/complex-tori-of-any-dimension/rank-eq-two-mul-finrank-complex.md)
- [The Riemann form](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/riemann-forms-of-complex-tori/riemann-form.md)

## Sources

- C. Birkenhake and H. Lange, [*Complex Abelian Varieties*](https://doi.org/10.1007/978-3-662-06307-1), 2nd ed., Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, §1.3–§1.4, Proposition 1.3.2 and Proposition 1.4.2.
- P. Griffiths and J. Harris, [*Principles of Algebraic Geometry*](https://doi.org/10.1002/9781118032527), Wiley Classics Library, 1994, Ch. 2, §6, pp. 301–302.
- C. Voisin, [*Hodge Theory and Complex Algebraic Geometry, I*](https://doi.org/10.1017/CBO9780511615344), Cambridge Studies in Advanced Mathematics 76, Cambridge University Press, 2002, §7.2.2, pp. 166–168.
