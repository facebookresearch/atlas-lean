# Airy spectral curve topological recursion and Witten–Kontsevich correlators

On the Airy spectral curve $(\mathbb{P}^1, x(z) = \frac{1}{2}z^2, y(z) = z, B(z_1, z_2) = \frac{dz_1\,dz_2}{(z_1 - z_2)^2})$, Eynard–Orantin topological recursion reproduces the exact Witten–Kontsevich $\psi$-class intersection numbers for every $(g, n)$ with $2g - 2 + n > 0$.

The Airy spectral curve has a single simple ramification point at $z = 0$ with Galois involution $\sigma(z) = -z$, $\omega_{0,1}(z) = z^2\,dz$, and explicit recursion kernel

$$K(z_0, z) = \frac{\frac{1}{2}\int_{-z}^z \frac{dz_0\,dz'}{(z_0 - z')^2}}{2z^2\,dz} = \frac{dz_0}{2 z (z_0^2 - z^2)\, dz}.$$

**Theorem (Eynard–Orantin 2007).** For all $g \ge 0$ and $n \ge 1$ with $2g - 2 + n > 0$,

$$\omega_{g,n}^{\mathrm{Airy}}(z_1, \dots, z_n) = (-1)^n \sum_{\substack{d_1, \dots, d_n \ge 0 \\ \sum d_i = 3g - 3 + n}} \langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g \prod_{i=1}^n \frac{(2d_i + 1)!! \, dz_i}{z_i^{2d_i + 2}}.$$

**Proof and low-degree checks.** Substituting this expansion into the Eynard–Orantin residue formula at $z = 0$ and computing Laurent residues directly matches the DVV recursion coefficient by coefficient. In particular:

- $(g, n) = (0, 3)$: $\omega_{0,3}^{\mathrm{Airy}}(z_0, z_1, z_2) = -\frac{dz_0\,dz_1\,dz_2}{z_0^2 z_1^2 z_2^2}$, matching $(-1)^3 \langle \tau_0^3 \rangle_0 (1!!)^3 = -1$;
- $(g, n) = (1, 1)$: $\omega_{1,1}^{\mathrm{Airy}}(z_0) = \operatorname{Res}_{z=0} \frac{dz_0}{2z(z_0^2 - z^2)}\bigl(-\frac{dz}{4z^2}\bigr) = -\frac{dz_0}{8 z_0^4}$, matching $(-1)^1 \langle \tau_1 \rangle_1 \cdot 3!! = -\frac{3}{24} = -\frac{1}{8}$;
- $(g, n) = (0, 4)$: $\omega_{0,4}^{\mathrm{Airy}}(z_0, z_1, z_2, z_3) = +3\left(\sum_{i=0}^3 \frac{1}{z_i^2}\right) \prod_{j=0}^3 \frac{dz_j}{z_j^2}$, matching $(-1)^4 \langle \tau_1 \tau_0^3 \rangle_0 \cdot 3!! = +3$ (and with $\Phi(z) = \frac{z^3}{3}$, $\operatorname{Res}_{z=0} \Phi(z)\,\omega_{0,4}^{\mathrm{Airy}}(z, z_1, z_2, z_3) = \frac{dz_1\,dz_2\,dz_3}{z_1^2 z_2^2 z_3^2} = (-1)\,\omega_{0,3}^{\mathrm{Airy}}(z_1, z_2, z_3)$, verifying the $(2 - 2g - n)$ dilaton sign).

## Depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)
- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](../witten-kontsevich-and-kdv/descendant-intersection-numbers.md)

## Proof depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)
- [Symmetry, pole structure, and dilaton equation for topological recursion correlators](symmetry-poles-and-dilaton-equation-of-topological-recursion.md)
- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](../witten-kontsevich-and-kdv/descendant-intersection-numbers.md)
- [Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions](../witten-kontsevich-and-kdv/dvv-recursion-from-virasoro-constraints.md)
- [The Witten–Kontsevich theorem](../witten-kontsevich-and-kdv/witten-kontsevich-theorem.md)

## Sources

- B. Eynard and N. Orantin, *Invariants of algebraic curves and topological expansion*, Commun. Number Theory Phys. 1 (2007), §6.1, pp. 402–406, [https://doi.org/10.4310/CNTP.2007.v1.n2.a4](https://doi.org/10.4310/CNTP.2007.v1.n2.a4).
- B. Eynard, *Counting Surfaces*, Birkhäuser, 2016, Chapter 5, §5.3.1, pp. 218–222, [https://doi.org/10.1007/978-3-7643-8797-6](https://doi.org/10.1007/978-3-7643-8797-6).
