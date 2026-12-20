# Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$

For $2g - 2 + n > 0$ and each integer $a \ge 0$, the Arbarello–Cornalba $\kappa$-class is the pushforward $\kappa_a := \pi_*(\psi_{n+1}^{a+1}) \in A^a(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ along the forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$.

Let $K = c_1(\omega_\pi)$ and $K_{\log} = c_1(\omega_\pi(\sum_{i=1}^n \sigma_i)) = K + \sum_{i=1}^n [\sigma_i]$ on the universal curve $\overline{\mathcal{C}}_{g,n} \cong \overline{\mathcal{M}}_{g,n+1}$. Because $\psi_{n+1} = K_{\log}$ on $\overline{\mathcal{M}}_{g,n+1}$ (using $\sigma_i^* K_{\log} = 0$ and the identification of $\sigma_i$ with $D_{i,n+1}$), the Arbarello–Cornalba classes agree with the logarithmic pushforwards $\kappa_a = \pi_*(K_{\log}^{a+1})$ and satisfy:

1. $\kappa_0 = \pi_*(\psi_{n+1}) = (2g - 2 + n)[\overline{\mathcal{M}}_{g,n}]$;
2. for every $a \ge 1$, the Mumford–Morita–Miller class $\kappa_a^{\mathrm{M}} := \pi_*(K^{a+1})$ differs from $\kappa_a$ by the sum of the $a$-th powers of the $\psi$-classes:

$$\kappa_a = \kappa_a^{\mathrm{M}} + \sum_{i=1}^n \psi_i^a \qquad (a \ge 1),$$

while for $n = 0$ ($g \ge 2$) the two conventions coincide ($\kappa_a = \kappa_a^{\mathrm{M}}$);
3. under every boundary clutching morphism $\xi_\Gamma \colon \overline{\mathcal{M}}_\Gamma \to \overline{\mathcal{M}}_{g,n}$, the Arbarello–Cornalba classes are strictly additive over vertices: $\xi_\Gamma^* \kappa_a = \sum_{x \in V(\Gamma)} \operatorname{pr}_x^* \kappa_a^{(x)}$.

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Relative dualizing sheaf on the universal stable curve](../stable-curves-and-deligne-mumford/dualizing-sheaf-and-canonical-class-on-universal-curve.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/universal-curve-and-forgetful-morphism.md)
- [Relative dualizing sheaf on the universal stable curve](../stable-curves-and-deligne-mumford/dualizing-sheaf-and-canonical-class-on-universal-curve.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)

## Sources

- D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in *Arithmetic and Geometry, Vol. II*, Birkhäuser, 1983, §4, pp. 291–295, [https://doi.org/10.1007/978-1-4757-9286-7_12](https://doi.org/10.1007/978-1-4757-9286-7_12).
- E. Arbarello and M. Cornalba, *Combinatorial and algebro-geometric cohomology classes on the moduli spaces of curves*, J. Algebraic Geom. 5 (1996), §1, Lemma 1.1 and eq. (1.1), pp. 706–711.
- E. Arbarello, M. Cornalba, and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*, Springer, 2011, Chapter XVII, §4, pp. 569–574, [https://doi.org/10.1007/978-3-540-69392-5](https://doi.org/10.1007/978-3-540-69392-5).
