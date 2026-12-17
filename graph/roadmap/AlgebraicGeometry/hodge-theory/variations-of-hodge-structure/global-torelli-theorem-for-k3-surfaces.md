# Global Torelli theorem for K3 surfaces

Two complex K3 surfaces are isomorphic if and only if there exists a Hodge isometry between their second integral cohomology lattices; a Hodge isometry mapping a Kähler class to a Kähler class is induced by a unique isomorphism.

Let $X$ and $X'$ be complex K3 surfaces. A **Hodge isometry** $\phi : H^2(X', \mathbb{Z}) \xrightarrow{\sim} H^2(X, \mathbb{Z})$ is an isomorphism of abelian groups that preserves the cup-product intersection pairing and whose $\mathbb{C}$-linear extension maps $H^{2,0}(X')$ onto $H^{2,0}(X)$ (equivalently preserves the weight-$2$ integral Hodge structure). Let $\mathcal{K}_X \subset H^{1,1}_{\mathbb{R}}(X)$ denote the open Kähler cone of $X$.

**Global Torelli theorem (Piatetski-Shapiro–Shafarevich 1971; Burns–Rapoport 1975; Looijenga–Peters 1980; Siu 1983).**

1. **Strong form.** If $\phi : H^2(X', \mathbb{Z}) \xrightarrow{\sim} H^2(X, \mathbb{Z})$ is a Hodge isometry such that $\phi(\mathcal{K}_{X'}) \cap \mathcal{K}_X \ne \emptyset$ (equivalently, for algebraic K3 surfaces, $\phi$ sends an ample class of $X'$ to an ample class of $X$), then there exists a unique biholomorphism $f : X \xrightarrow{\sim} X'$ with $f^* = \phi$.
2. **Weak form.** $X$ and $X'$ are isomorphic if and only if there exists a Hodge isometry $H^2(X', \mathbb{Z}) \xrightarrow{\sim} H^2(X, \mathbb{Z})$ (any Hodge isometry can be modified by $\pm 1$ and Picard–Lefschetz reflections in $(-2)$-curves to preserve the Kähler cone).
3. **Surjectivity of the period map (Kulikov 1977; Persson–Pinkham 1981; Todorov 1980).** Every point of the K3 period domain $\Omega$ is the period of a marked complex K3 surface.

## Expansion

- Establish density of Kummer periods in the K3 period domain $\Omega$, including realization of the relevant lattice periods by special Kummer surfaces, and prove the special Torelli theorem for those surfaces.
- Inside the component of the positive cone containing a Kähler class, characterize the Kähler cone by positive pairing with all smooth rational $(-2)$-curves. After possibly negating the Hodge isometry to preserve components, use the Weyl action to match chambers.
- Prove Burns–Rapoport specialization along marked families, including control of limiting graphs by $(-2)$-curves and the role of elementary flops.
- Prove that the action of $\operatorname{Aut}(X)$ on $H^2(X,\mathbb Z)$ is faithful. The deformation argument in Burns and Rapoport, §1, Proposition 1.1, uses faithfulness for algebraic K3 surfaces and density of algebraic K3 periods in $\Omega$.

## Depends on

- [Local Torelli theorem for K3 surfaces](local-torelli-for-k3-surfaces.md)
- [Integral cup-product lattice of a K3 surface](../k3-surfaces-hyperkahler-manifolds-and-kahler-cones/k3-integral-lattice/integral-k3-cup-lattice.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)

## Proof depends on


- [Local Torelli theorem for K3 surfaces](local-torelli-for-k3-surfaces.md)
- [Integral cup-product lattice of a K3 surface](../k3-surfaces-hyperkahler-manifolds-and-kahler-cones/k3-integral-lattice/integral-k3-cup-lattice.md)
- [Hodge–Riemann bilinear relations](../kahler-hodge-theory/hodge-riemann-bilinear-relations.md)
- [Weyl group of a K3 surface](k3-weyl-group.md)
- [Integral classes in the projective K3 root chamber are ample](k3-integral-root-chamber-ampleness.md)

## Sources

- I. I. Piatetski-Shapiro and I. R. Shafarevich, *A Torelli theorem for algebraic surfaces of type K3*, [Izv. Akad. Nauk SSSR Ser. Mat. 35 (1971), 530–572](https://doi.org/10.1070/IM1971v005n03ABEH001075), §1–§8.
- D. Burns and M. Rapoport, *On the Torelli problem for kählerian K3 surfaces*, [Ann. Sci. Éc. Norm. Supér. (4) 8 (1975), 235–273](https://doi.org/10.24033/asens.1287), Theorem 1.
- D. Huybrechts, [*Lectures on K3 Surfaces*](https://doi.org/10.1017/CBO9781316594193), Cambridge Studies in Advanced Mathematics 158, Cambridge University Press, 2016, Ch. 7, §4–§5, Theorem 7.4.1 (surjectivity) and Theorem 7.5.3 (Global Torelli).
- W. P. Barth, K. Hulek, C. A. M. Peters, and A. Van de Ven, [*Compact Complex Surfaces*](https://doi.org/10.1007/978-3-642-57739-0), 2nd ed., Ergebnisse der Mathematik 4, Springer, 2004, Ch. VIII, §11, Theorem 11.1, and §14, Theorem 14.1.
