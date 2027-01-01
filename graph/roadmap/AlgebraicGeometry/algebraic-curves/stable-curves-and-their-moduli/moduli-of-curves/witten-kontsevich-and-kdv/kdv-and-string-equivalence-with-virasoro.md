# Equivalence of the KdV hierarchy plus string equation with Virasoro constraints

For a formal power series $Z(\mathbf{t}; \hbar) = \exp(\sum_{g \ge 0} \hbar^{2g-2} F_g(\mathbf{t}))$ normalized by $F_g(0) = 0$, the following two conditions are equivalent: (1) $u = \hbar^2 \partial_{t_0}^2 \log Z$ satisfies the KdV hierarchy together with the string equation $L_{-1} Z = 0$; (2) $Z$ satisfies all Virasoro constraints $L_m Z = 0$ for every $m \ge -1$.

In particular, there is a unique normalized formal series $Z(\mathbf{t}; \hbar)$ satisfying either (and hence both) systems. The forward implication (KdV + string $\implies$ Virasoro) proceeds either via the Sato Grassmannian / Kac–Schwarz characterization (showing $z^2 W \subseteq W$ and $A W \subseteq W$ forces $z^{2m} A W \subseteq W$ for all $m \ge 0$, whose bosonic image is the Virasoro constraint $L_{m-1} \tau = 0$) or via direct commutation of the Virasoro operators with the Gel'fand–Dikii flows. The reverse implication follows because the DVV recursion uniquely determines $Z$ from $L_m Z = 0$ ($m \ge -1$), while the Kac–Schwarz Airy $\tau$-function already satisfies both KdV and all $L_m Z = 0$.

## Depends on

- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series](virasoro-operators-for-witten-kontsevich.md)
- [Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions](dvv-recursion-from-virasoro-constraints.md)
- [Kac–Schwarz operator and Sato Grassmannian characterization of the Airy $\tau$-function](sato-grassmannian-and-kac-schwarz-point.md)

## Proof depends on

- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series](virasoro-operators-for-witten-kontsevich.md)
- [Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions](dvv-recursion-from-virasoro-constraints.md)
- [Kac–Schwarz operator and Sato Grassmannian characterization of the Airy $\tau$-function](sato-grassmannian-and-kac-schwarz-point.md)
- [Definition of iteration of a self-map](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/iteration-of-a-self-map/definition-of-iteration-of-a-self-map.md), for the convention that the zeroth iterate is the identity.
- [Iterates preserve an invariant subset](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/equality-of-functions-on-the-whole-domain/iterates-preserve-an-invariant-subset.md), for invariance of $W$ under repeated multiplication by $z^2$.
- [Composition of maps between subsets](../../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/equality-of-functions-on-the-whole-domain/composition-of-maps-between-subsets.md), for the composite that applies $A$ first and then multiplies by $z^{2m}$.

## Expansion

This theorem is still to be expanded into modular steps:

- Sato's boson–fermion correspondence linking the infinite wedge / Sato Grassmannian to Hirota bilinear equations for the $2$-reduced KP (KdV) hierarchy (Sato 1981; Mulase 1994, §2–§3);
- computation of the bosonic representation of the $W_{1+\infty}$ operators $z^{2m} A$ recovering the exact Witten–Kontsevich Virasoro operators $L_{m-1}$ for all $m \ge 0$ (Kac–Schwarz 1991, §3; Dijkgraaf–Verlinde–Verlinde 1991, §3);
- uniqueness proof showing that KdV + string equation determines every coefficient of $F_g$ inductively without circularity (Witten 1991, §2.3).

## Sources

- R. Dijkgraaf, H. Verlinde, and E. Verlinde, *Loop equations and Virasoro constraints in non-perturbative two-dimensional quantum gravity*, Nuclear Phys. B 348 (1991), §2–§3, pp. 435–456, [https://doi.org/10.1016/0550-3213(91)90199-8](https://doi.org/10.1016/0550-3213(91)90199-8).
- V. Kac and A. Schwarz, *Geometric interpretation of the partition function of 2D gravity*, Phys. Lett. B 257 (1991), pp. 329–334, [https://doi.org/10.1016/0370-2693(91)91901-7](https://doi.org/10.1016/0370-2693(91)91901-7).
- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §4.3, pp. 19–23, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
