# Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$

For $2g - 2 + n > 0$ and each integer $k \ge 0$, the $k$-th Hodge class on $\overline{\mathcal{M}}_{g,n}$ is the $k$-th Chern class $\lambda_k := c_k(\mathbb{E}) \in A^k(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ of the rank-$g$ Hodge bundle $\mathbb{E} = \pi_* \omega_\pi$.

By the rank of $\mathbb{E}$, $\lambda_0 = 1$ and $\lambda_k = 0$ for every $k > g$ (in particular, $\lambda_k = 0$ for all $k \ge 1$ when $g = 0$). Writing $c(\mathbb{E}) = \sum_{k=0}^g \lambda_k$ and $c(\mathbb{E}^\vee) = \sum_{k=0}^g (-1)^k \lambda_k$, the functoriality of $\mathbb{E}$ yields the exact pullback rules:

1. **Forgetful pullback**: $\pi^* \lambda_k = \lambda_k$ under $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$;
2. **Separating clutching**: $\xi_{h,S}^* c(\mathbb{E}) = \operatorname{pr}_1^* c(\mathbb{E}_h) \cdot \operatorname{pr}_2^* c(\mathbb{E}_{g-h})$, so $\xi_{h,S}^* \lambda_k = \sum_{a+b=k} \operatorname{pr}_1^* \lambda_a \cdot \operatorname{pr}_2^* \lambda_b$;
3. **Non-separating clutching** ($g \ge 1$): the short exact sequence $0 \to \mathbb{E}_{g-1,n+2} \to \xi_{\mathrm{irr}}^* \mathbb{E}_{g,n} \to \mathcal{O} \to 0$ gives $\xi_{\mathrm{irr}}^* c(\mathbb{E}_{g,n}) = c(\mathbb{E}_{g-1,n+2})$, hence in particular $\xi_{\mathrm{irr}}^* \lambda_g = 0$ (so $\lambda_g$ vanishes on $\Delta_{\mathrm{irr}}$).

## Depends on

- [The Hodge bundle $\mathbb{E}$ on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/hodge-bundle-on-mbar-gn.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)
- [Rational Chow Group](../../../../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-chow-groups/rational-chow-group.md)
- [Chern Cap](../../../../intersection-theory/chow-groups-and-intersection-degrees/integral-chow-chern-models/chern-cap.md)

## Proof depends on

- [The Hodge bundle $\mathbb{E}$ on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/hodge-bundle-on-mbar-gn.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)
- [Rational Chow Group](../../../../algebraic-stacks/chow-groups-of-stacks-and-intrinsic-normal-cones/stack-chow-groups/rational-chow-group.md)
- [Chern Cap](../../../../intersection-theory/chow-groups-and-intersection-degrees/integral-chow-chern-models/chern-cap.md)

## Sources

- D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in *Arithmetic and Geometry, Vol. II*, Birkhäuser, 1983, §5, pp. 295–305, [https://doi.org/10.1007/978-1-4757-9286-7_12](https://doi.org/10.1007/978-1-4757-9286-7_12).
- C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139 (2000), §1, pp. 175–179, [https://doi.org/10.1007/s002229900028](https://doi.org/10.1007/s002229900028).
