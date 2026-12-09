# The string equation for $\psi$-class intersection numbers

For all $g, n \ge 0$ with $2g - 2 + n > 0$ and non-negative integers $d_1, \dots, d_n$, inserting a $\psi_{n+1}^0$ factor satisfies the string equation reducing an $(n+1)$-point integral on $\overline{\mathcal{M}}_{g,n+1}$ to a sum of $n$-point integrals on $\overline{\mathcal{M}}_{g,n}$.

Specifically, for every $g, n \ge 0$ with $2g - 2 + n > 0$ and every tuple $(d_1, \dots, d_n) \in \mathbb{Z}_{\ge 0}^n$,

$$\int_{\overline{\mathcal{M}}_{g,n+1}} \psi_1^{d_1} \cdots \psi_n^{d_n} = \sum_{\substack{1 \le i \le n \\ d_i > 0}} \int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{d_1} \cdots \psi_i^{d_i - 1} \cdots \psi_n^{d_n},$$

where an integral vanishes unless the integrand's codimension equals $\dim \overline{\mathcal{M}}_{g,n+1} = 3g - 2 + n$ (equivalently $\sum_{i=1}^n d_i = 3g - 2 + n$). More generally, for any class $\alpha \in A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ (in particular any polynomial in Hodge classes $\lambda_k$, which satisfy $\pi^* \lambda_k = \lambda_k$),

$$\int_{\overline{\mathcal{M}}_{g,n+1}} \pi^*(\alpha) \, \psi_1^{d_1} \cdots \psi_n^{d_n} = \sum_{\substack{1 \le i \le n \\ d_i > 0}} \int_{\overline{\mathcal{M}}_{g,n}} \alpha \, \psi_1^{d_1} \cdots \psi_i^{d_i - 1} \cdots \psi_n^{d_n}.$$

The proof substitutes $\psi_i^{d_i} = \pi^*(\psi_i^{d_i}) + \pi^*(\psi_i^{d_i - 1}) [D_{i,n+1}]$, uses pairwise disjointness $[D_{i,n+1}] \cdot [D_{j,n+1}] = 0$ for $i \ne j$, and applies the projection formula to $\pi_*([\overline{\mathcal{M}}_{g,n+1}]) = 0$ and $\pi_*([D_{i,n+1}]) = [\overline{\mathcal{M}}_{g,n}]$.

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Comparison of $\psi$-classes under the forgetful morphism](psi-class-pullback-comparison-lemma.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [Compatibility of forgetful and boundary clutching morphisms](../stable-curves-and-deligne-mumford/stabilization-and-gluing-compatibility-for-forgetful-maps.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, eq. (2.25), pp. 251–252, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XVII, §4, eq. (4.30), pp. 575–576, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
