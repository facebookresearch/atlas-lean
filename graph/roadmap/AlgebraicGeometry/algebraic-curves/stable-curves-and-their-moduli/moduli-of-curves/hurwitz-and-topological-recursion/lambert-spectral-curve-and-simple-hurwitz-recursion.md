# Lambert spectral curve and topological recursion for simple Hurwitz numbers

The Bouchard–Mariño conjecture, proved by Eynard–Mulase–Safnuk (2011) and Borot–Eynard–Mulase–Safnuk (2011), states that Eynard–Orantin topological recursion on the Lambert spectral curve $x(z) = -z + \ln z$, $y(z) = z$ generates all connected simple Hurwitz numbers.

Consider the **Lambert spectral curve** on $\Sigma = \mathbb{C}^* = \mathbb{P}^1 \setminus \{0, \infty\}$ parametrized by

$$x(z) = -z + \ln z \qquad \text{(equivalently } e^{x(z)} = z e^{-z}\text{)}, \qquad y(z) = z, \qquad B(z_1, z_2) = \frac{dz_1 \, dz_2}{(z_1 - z_2)^2}.$$

Here $dx(z) = \frac{1 - z}{z}\,dz$ has a unique simple ramification point at $z = 1$ with $dy(1) = 1 \ne 0$.

**Theorem (Eynard–Mulase–Safnuk 2011).** For all $g \ge 0$ and $n \ge 1$ with $2g - 2 + n > 0$, expanding the Eynard–Orantin correlator $\omega_{g,n}^{\mathrm{Lambert}}(z_1, \dots, z_n)$ around $e^{x_i} = z_i e^{-z_i} = 0$ yields the generating series of connected labeled simple Hurwitz numbers:

$$\omega_{g,n}^{\mathrm{Lambert}}(z_1, \dots, z_n) = \sum_{\mu_1, \dots, \mu_n \ge 1} \frac{H_{g;\mu}^{\mathrm{lab}}}{(2g - 2 + |\mu| + n)!} \prod_{i=1}^n \mu_i \, e^{\mu_i x(z_i)} \, dx(z_i).$$

Equivalently, applying the discrete Laplace transform to the Goulden–Jackson cut-and-join equation produces the Eynard–Orantin residue recursion on the Lambert curve, and combining with the ELSV formula expresses the local expansion at $z = 1$ as the generating series of linear Hodge integrals $\int_{\overline{\mathcal{M}}_{g,n}} \Lambda_g^\vee(1) \prod \psi_i^{d_i}$.

## Depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)
- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)

## Proof depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)
- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [The Ekedahl–Lando–Shapiro–Vainshtein (ELSV) formula](elsv-formula-and-its-proof/elsv-formula-for-simple-hurwitz-numbers.md)
- [Goulden–Jackson cut-and-join operator and PDE for Hurwitz numbers](goulden-jackson-cut-and-join-equation.md)
- [Lagrange–Bürmann formula from the fixed-point equation alone](../../../../../RingTheory/formal-power-series/lagrange-inversion-theorem/fps-lagrange-burmann-coeff.md), for the expansion of $z$ in powers of $e^{x} = z e^{-z}$
- [Polynomiality of the stable ELSV transform on the Lambert curve](stable-elsv-transform-polynomiality.md)
- [Unstable two-point Hurwitz differential on the Lambert curve](unstable-two-point-hurwitz-differential.md)
- [Polynomial cut-and-join recursion on the Lambert curve](lambert-polynomial-cut-and-join-recursion.md)

## Expansion


The stable ELSV transform gives polynomial primitives and locates the possible poles of the Hurwitz differentials at $z=1$. The unstable two-point formula and the polynomial cut-and-join identity provide the inputs for the local calculation. The remaining step is to take the trace along the local two-sheeted projection, summing over the two points exchanged by the deck involution, then to take principal parts (Eynard–Mulase–Safnuk, §7), and to show that this gives the Eynard–Orantin residue recursion.

## Sources

- V. Bouchard and M. Mariño, *Hurwitz numbers, matrix models and enumerative geometry*, in *From Hodge Theory to Integrability and TQFT: $tt^*$-Geometry*, Proc. Sympos. Pure Math. 78, AMS, 2008, Conjecture, pp. 263–283, [https://doi.org/10.1090/pspum/078/2483754](https://doi.org/10.1090/pspum/078/2483754).
- B. Eynard, M. Mulase, and B. Safnuk, *The Laplace transform of the cut-and-join equation and the Bouchard–Mariño conjecture on Hurwitz numbers*, Publ. Res. Inst. Math. Sci. 47 (2011), Theorem 1.1, pp. 629–670, [https://doi.org/10.2977/PRIMS/47](https://doi.org/10.2977/PRIMS/47).
- G. Borot, B. Eynard, M. Mulase, and B. Safnuk, *A matrix model for simple Hurwitz numbers, and topological recursion*, J. Geom. Phys. 61 (2011), Theorem 1.1, pp. 522–540, [https://doi.org/10.1016/j.geomphys.2010.10.017](https://doi.org/10.1016/j.geomphys.2010.10.017).
