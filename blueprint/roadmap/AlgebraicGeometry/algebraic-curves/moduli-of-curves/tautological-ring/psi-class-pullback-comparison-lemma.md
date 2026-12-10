# Comparison of $\psi$-classes under the forgetful morphism

For $2g - 2 + n > 0$, the forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$ satisfies the comparison identity $\psi_i = \pi^* \psi_i + [D_{i,n+1}]$ in $A^1(\overline{\mathcal{M}}_{g,n+1}, \mathbb{Q})$ for every $1 \le i \le n$, together with $\psi_i \cdot [D_{i,n+1}] = 0$.

Here $D_{i,n+1} \subset \overline{\mathcal{M}}_{g,n+1}$ is the smooth boundary divisor (image of the $i$-th section $\sigma_i \colon \overline{\mathcal{M}}_{g,n} \to \overline{\mathcal{M}}_{g,n+1}$) parametrizing curves where markings $i$ and $n+1$ lie on a rational tail attached at a single node.

1. The stabilization map $c \colon \overline{\mathcal{C}}_{g,n+1} \to \overline{\mathcal{C}}_{g,n} \times_{\overline{\mathcal{M}}_{g,n}} \overline{\mathcal{M}}_{g,n+1}$ contracts the rational tail over $D_{i,n+1}$, yielding a canonical section of $\mathbb{L}_i \otimes (\pi^* \mathbb{L}_i)^\vee$ whose zero divisor is precisely $D_{i,n+1}$, hence

$$\psi_i = \pi^* \psi_i + [D_{i,n+1}].$$

2. On the divisor $D_{i,n+1} \cong \overline{\mathcal{M}}_{0,3} \times \overline{\mathcal{M}}_{g,n}$, marking $i$ lies on the rigid $\overline{\mathcal{M}}_{0,3}$ factor where $\psi_i^{(0,3)} = 0$, so $\psi_i \cdot [D_{i,n+1}] = 0$.
3. By induction on $d \ge 1$, multiplying by $\psi_i^{d-1}$ yields the power comparison identity

$$\psi_i^d = \pi^*(\psi_i^d) + \pi^*(\psi_i^{d-1}) \cdot [D_{i,n+1}] \qquad (d \ge 1).$$

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Compatibility of forgetful and boundary clutching morphisms](../stable-curves-and-deligne-mumford/stabilization-and-gluing-compatibility-for-forgetful-maps.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, pp. 249–252, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- E. Arbarello and M. Cornalba, *Combinatorial and algebro-geometric cohomology classes on the moduli spaces of curves*, J. Algebraic Geom. 5 (1996), §1, Lemma 1.3, pp. 710–711.
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XVII, Lemma 4.28, pp. 574–576, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
