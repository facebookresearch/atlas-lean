# Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$

For integers $g \ge 0$, $n \ge 1$ with $2g - 2 + n > 0$, and $d_1, \dots, d_n \ge 0$, the Witten descendant intersection number $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g \in \mathbb{Q}$ is the top-degree integral of $\psi_1^{d_1} \cdots \psi_n^{d_n}$ over the Deligne–Mumford stack $\overline{\mathcal{M}}_{g,n}$.

Explicitly, in Witten's correlator notation:

$$\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g := \int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{d_1} \cdots \psi_n^{d_n} \in \mathbb{Q}$$

whenever $2g - 2 + n > 0$ and the **dimension constraint** holds:

$$\sum_{i=1}^n d_i = \dim \overline{\mathcal{M}}_{g,n} = 3g - 3 + n;$$

otherwise $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g := 0$ (including whenever any $d_i < 0$ or $2g - 2 + n \le 0$). Because permuting the $n$ marked points acts by automorphisms of $\overline{\mathcal{M}}_{g,n}$ preserving orientation, the correlator is completely symmetric in $(d_1, \dots, d_n)$.

At the base case $(g, n) = (0, 3)$, $\overline{\mathcal{M}}_{0,3} \cong \operatorname{Spec} \mathbb{Z}$ is a single reduced point with trivial stabilizer, giving the initial value

$$\langle \tau_0^3 \rangle_0 = \int_{\overline{\mathcal{M}}_{0,3}} 1 = 1.$$

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/psi-classes-on-mbar-gn.md)
- [Explicit structure of $\overline{\mathcal{M}}_{0,3}$, $\overline{\mathcal{M}}_{0,4}$, and $\overline{\mathcal{M}}_{0,5}$](../stable-curves-and-deligne-mumford/genus-zero-base-cases-mbar-0-3-0-4-0-5.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../tautological-ring/psi-classes-on-mbar-gn.md)
- [Explicit structure of $\overline{\mathcal{M}}_{0,3}$, $\overline{\mathcal{M}}_{0,4}$, and $\overline{\mathcal{M}}_{0,5}$](../stable-curves-and-deligne-mumford/genus-zero-base-cases-mbar-0-3-0-4-0-5.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, eq. (2.15), pp. 247–250, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), §1.1, pp. 1–4, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
