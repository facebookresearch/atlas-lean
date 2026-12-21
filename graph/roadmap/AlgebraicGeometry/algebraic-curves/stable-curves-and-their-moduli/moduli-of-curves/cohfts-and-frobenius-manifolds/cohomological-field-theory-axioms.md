# Kontsevich–Manin axioms for a cohomological field theory (CohFT)

A cohomological field theory (CohFT) on a finite-dimensional vector space $(V, \eta)$ with nondegenerate symmetric pairing $\eta$ is a collection of multilinear cohomology-valued maps $\Omega_{g,n} \colon V^{\otimes n} \to H^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ ($2g - 2 + n > 0$) compatible with permutations and all boundary clutching morphisms.

Let $V$ be a finite-dimensional $\mathbb{Q}$-vector space (or $\mathbb{C}$-vector space, optionally $\mathbb{Z}/2$-graded with super-symmetric signs; stated here in the even case) equipped with a nondegenerate symmetric bilinear form $\eta \colon V \otimes V \to \mathbb{Q}$ and inverse bivector $\eta^{-1} = \sum_{\alpha, \beta} \eta^{\alpha\beta} e_\alpha \otimes e_\beta \in V \otimes V$ in a basis $\{e_\alpha\}$. A **cohomological field theory (CohFT)** consists of linear maps

$$\Omega_{g,n} \colon V^{\otimes n} \longrightarrow H^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q}) \qquad (g, n \ge 0,\; 2g - 2 + n > 0)$$

satisfying three axioms:

1. **$S_n$-equivariance**: $\Omega_{g,n}$ is equivariant with respect to the symmetric-group action permuting the $n$ tensor factors of $V^{\otimes n}$ and the $n$ marked points of $\overline{\mathcal{M}}_{g,n}$;
2. **Separating splitting**: for every separating clutching $\xi_{h,S} \colon \overline{\mathcal{M}}_{h, |S|+1} \times \overline{\mathcal{M}}_{g-h, |S^c|+1} \to \overline{\mathcal{M}}_{g,n}$,

$$\xi_{h,S}^* \Omega_{g,n}(v_1, \dots, v_n) = \sum_{\alpha, \beta} \eta^{\alpha\beta} \, \Omega_{h,|S|+1}(v_S, e_\alpha) \otimes \Omega_{g-h, |S^c|+1}(e_\beta, v_{S^c});$$

3. **Non-separating splitting**: for $g \ge 1$ and $\xi_{\mathrm{irr}} \colon \overline{\mathcal{M}}_{g-1, n+2} \to \overline{\mathcal{M}}_{g,n}$,

$$\xi_{\mathrm{irr}}^* \Omega_{g,n}(v_1, \dots, v_n) = \sum_{\alpha, \beta} \eta^{\alpha\beta} \, \Omega_{g-1, n+2}(v_1, \dots, v_n, e_\alpha, e_\beta).$$

A CohFT has a **flat unit** $\mathbf{1} \in V$ if in addition $\Omega_{0,3}(v_1, v_2, \mathbf{1}) = \eta(v_1, v_2) \cdot 1 \in H^0(\overline{\mathcal{M}}_{0,3}, \mathbb{Q})$ and $\Omega_{g,n+1}(v_1, \dots, v_n, \mathbf{1}) = \pi^* \Omega_{g,n}(v_1, \dots, v_n)$ for all $2g - 2 + n > 0$.

## Depends on

- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Rational Chow Group](../../../../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-chow-groups/rational-chow-group.md)

## Proof depends on

- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Rational Chow Group](../../../../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-chow-groups/rational-chow-group.md)

## Sources

- M. Kontsevich and Y. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative geometry*, Comm. Math. Phys. 164 (1994), §2–§6, pp. 525–562, [https://doi.org/10.1007/BF02101490](https://doi.org/10.1007/BF02101490).
- R. Pandharipande, *Cohomological field theory calculations*, in *Proceedings of the International Congress of Mathematicians (Rio de Janeiro 2018)*, Vol. I, World Scientific, 2019, §1, pp. 869–898, [https://doi.org/10.1142/9789813272880_0031](https://doi.org/10.1142/9789813272880_0031).
