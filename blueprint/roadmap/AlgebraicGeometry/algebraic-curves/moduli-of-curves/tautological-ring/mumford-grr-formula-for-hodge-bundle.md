# Mumford's Grothendieck–Riemann–Roch formula for $\operatorname{ch}(\mathbb{E})$

Applying Grothendieck–Riemann–Roch to the universal curve $\pi \colon \overline{\mathcal{C}}_{g,n} \to \overline{\mathcal{M}}_{g,n}$ and the dualizing sheaf $\omega_\pi$ computes every Chern character component $\operatorname{ch}_m(\mathbb{E})$ explicitly in terms of Bernoulli numbers, $\kappa$-classes, $\psi$-classes, and boundary strata.

For $2g - 2 + n > 0$, let $B_{2k}$ denote the Bernoulli numbers ($B_2 = \frac{1}{6}$, $B_4 = -\frac{1}{30}$, $B_6 = \frac{1}{42}$, defined by $\frac{t}{e^t - 1} = 1 - \frac{t}{2} + \sum_{k \ge 1} \frac{B_{2k}}{(2k)!} t^{2k}$). Then in $A^*(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$:

1. all positive even components vanish: $\operatorname{ch}_{2k}(\mathbb{E}) = 0$ for every integer $k \ge 1$ (while $\operatorname{ch}_0(\mathbb{E}) = g$);
2. for every integer $k \ge 1$, the odd component $\operatorname{ch}_{2k-1}(\mathbb{E}) \in A^{2k-1}(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ is given in terms of Arbarello–Cornalba $\kappa$-classes by

$$\operatorname{ch}_{2k-1}(\mathbb{E}) = \frac{B_{2k}}{(2k)!} \left( \kappa_{2k-1} - \sum_{i=1}^n \psi_i^{2k-1} + \frac{1}{2} (\xi_{\mathrm{irr}})_* \sum_{j=0}^{2k-2} (-1)^j \psi_{n+1}^j \psi_{n+2}^{2k-2-j} + \frac{1}{2} \sum_{(h, S)} (\xi_{h, S})_* \sum_{j=0}^{2k-2} (-1)^j \psi_\star^j \psi_\bullet^{2k-2-j} \right),$$

where the second boundary sum runs over all **ordered** pairs $(h, S)$ satisfying $2h - 1 + |S| > 0$ and $2(g - h) - 1 + |S^c| > 0$ (and the $\xi_{\mathrm{irr}}$ term is omitted when $g = 0$).

At $k = 1$ ($B_2/2! = 1/12$), each unordered separating divisor $\delta_{h,S}$ occurs twice in the ordered sum (with $(h, S)$ and $(g - h, S^c)$) while $\frac{1}{2}(\xi_{\mathrm{irr}})_*(1) = \delta_{\mathrm{irr}}$, giving exactly $\lambda_1 = \operatorname{ch}_1(\mathbb{E}) = \frac{1}{12}(\kappa_1 - \sum_{i=1}^n \psi_i + \delta)$, where $\delta = \delta_{\mathrm{irr}} + \sum \delta_{h,S}$ is the total boundary divisor class.

## Depends on

- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)

## Proof depends on

- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](kappa-classes-on-mbar-gn.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Boundary clutching morphisms on $\overline{\mathcal{M}}_{g,n}$](../stable-curves-and-deligne-mumford/boundary-clutching-morphisms.md)
- [Normal bundle and self-intersection of boundary clutching morphisms](../stable-curves-and-deligne-mumford/excess-and-normal-bundle-of-boundary-clutching.md)

## Sources

- D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in *Arithmetic and Geometry, Vol. II*, Birkhäuser, 1983, §5, Theorem 5.10, pp. 302–307, [https://doi.org/10.1007/978-1-4757-9286-7_12](https://doi.org/10.1007/978-1-4757-9286-7_12).
- C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139 (2000), §1.1, eq. (3), pp. 176–178, [https://doi.org/10.1007/s002229900028](https://doi.org/10.1007/s002229900028).
- G. Bini, *Generalized Hodge classes on the moduli space of curves*, Beitr. Algebra Geom. 44 (2003), §2, pp. 559–565; D. Zvonkine, *An introduction to moduli spaces of curves and their intersection theory*, EMS, 2012, §2.5, Theorem 2.13, pp. 694–697, [https://doi.org/10.4171/103-1/12](https://doi.org/10.4171/103-1/12).
