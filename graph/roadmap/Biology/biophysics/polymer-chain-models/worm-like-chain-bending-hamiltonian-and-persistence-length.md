# Bending Hamiltonian and persistence length of the worm-like chain

The continuum worm-like chain models a semiflexible polymer of contour length $L_c > 0$ as an inextensible space curve with quadratic curvature energy controlled by bending rigidity $\kappa > 0$, whose ratio to thermal energy $k_B T$ defines the three-dimensional persistence length $L_p = \kappa / (k_B T)$.

**Definition.** Fix contour length $L_c > 0$, bending rigidity $\kappa > 0$, temperature $T > 0$ ($k_B > 0$), and an applied end-to-end stretching force $f \ge 0$ along a unit axis $\hat{\mathbf{z}} \in S^2$. Let $\mathbf{r} \colon [0, L_c] \to \mathbb{R}^3$ be an arc-length-parametrized curve in $H^2([0, L_c], \mathbb{R}^3)$ satisfying the inextensibility constraint $|\mathbf{r}'(s)| = 1$ for every $s \in [0, L_c]$, with unit tangent $\mathbf{t}(s) = \mathbf{r}'(s)$.

The **Kratky–Porod bending Hamiltonian** and **stretched Hamiltonian** are

$$H_0[\mathbf{t}] = \frac{\kappa}{2} \int_0^{L_c} |\mathbf{t}'(s)|^2\, ds, \qquad H_f[\mathbf{t}] = H_0[\mathbf{t}] - f \int_0^{L_c} \mathbf{t}(s) \cdot \hat{\mathbf{z}}\, ds.$$

In three spatial dimensions the **thermal persistence length** is defined by

$$L_p = \frac{\kappa}{k_B T} > 0,$$

so that with $\beta = (k_B T)^{-1}$, the dimensionless stretched energy is

$$\beta H_f[\mathbf{t}] = \int_0^{L_c} \left(\frac{L_p}{2} |\mathbf{t}'(s)|^2 - \frac{f}{k_B T}\, \mathbf{t}(s) \cdot \hat{\mathbf{z}}\right) ds.$$

(For a planar chain confined to $\mathbb{R}^2$, one angular degree of freedom gives $L_p^{(2\mathrm{D})} = 2\kappa/(k_B T)$.)

## Depends on

- [Mean-square end-to-end distance of the worm-like chain](worm-like-chain-mean-square-end-to-end-distance-kratky-porod.md)

## Proof depends on

None.

## Sources

- J. F. Marko and E. D. Siggia, "Stretching DNA", *Macromolecules* 28(26) (1995), 8759–8770, Sec. II, Eqs. (1)–(3). <https://doi.org/10.1021/ma00130a008>
- M. Rubinstein and R. H. Colby, *Polymer Physics*, Oxford University Press (2003), Ch. 2 (worm-like chain bending energy and persistence length). <https://doi.org/10.1093/oso/9780198520597.001.0001>
