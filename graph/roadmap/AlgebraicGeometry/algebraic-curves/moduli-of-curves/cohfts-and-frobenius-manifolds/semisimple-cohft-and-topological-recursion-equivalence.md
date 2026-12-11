# Dunin-Barkowski–Orantin–Shadrin–Spitz equivalence of semisimple CohFTs and topological recursion

The Dunin-Barkowski–Orantin–Shadrin–Spitz (DOSS) theorem establishes a dictionary identifying the descendant correlators of any semisimple CohFT with flat unit (via Givental–Teleman reconstruction) with the Eynard–Orantin topological recursion correlators $\omega_{g,n}$ of a local spectral curve.

Let $\Omega$ be a semisimple CohFT on $(V, \eta)$ of dimension $N$ with flat unit $\mathbf{1}$, normalized idempotent basis $\{\tilde{e}_1, \dots, \tilde{e}_N\}$ ($\Delta_i = \eta(e_i, e_i)^{-1}$), and Givental $R$-matrix $R(z) \in G_+$. Construct a local spectral curve on a disjoint union of $N$ formal discs $U = \bigsqcup_{i=1}^N U_i$ with coordinates $\zeta_i$ by setting $x|_{U_i} = \frac{1}{2}\zeta_i^2 + x_i$, defining $dy|_{U_i}$ from the Laplace transform of $(R^{-1}(z)\mathbf{1})_i$, and defining the bidifferential $B$ on $U_i \times U_j$ from the Laplace transform of Givental's edge propagator $V_R(z, w)_{ij}$.

**Theorem (Dunin-Barkowski–Orantin–Shadrin–Spitz 2014).** Under this local spectral-curve dictionary, for every $g \ge 0$ and $n \ge 1$ with $2g - 2 + n > 0$, the Eynard–Orantin multidifferential $\omega_{g,n}(z_1, \dots, z_n)$ expands in the auxiliary basis $\xi_{i, d}$ with coefficients equal precisely to the descendant correlators of the CohFT $\Omega$:

$$\omega_{g,n}(z_1, \dots, z_n) = \sum_{i_1, \dots, i_n = 1}^N \sum_{d_1, \dots, d_n \ge 0} \left( \int_{\overline{\mathcal{M}}_{g,n}} \Omega_{g,n}(\tilde{e}_{i_1}, \dots, \tilde{e}_{i_n}) \prod_{k=1}^n \psi_k^{d_k} \right) \prod_{k=1}^n \xi_{i_k, d_k}(z_k).$$

Conversely, any regular global Eynard–Orantin spectral curve with $N$ simple ramification points defines a semisimple CohFT (up to global specialization of $T(z)$) when its local Laplace data satisfy the flat-unit condition.

## Depends on

- [Teleman's classification theorem for semisimple cohomological field theories](teleman-classification-of-semisimple-cohfts.md)
- [Eynard's intersection-number formula for topological recursion](../hurwitz-and-topological-recursion/eynard-tautological-intersection-formula-for-tr.md)
- [Airy spectral curve topological recursion and Witten–Kontsevich correlators](../hurwitz-and-topological-recursion/airy-spectral-curve-and-witten-kontsevich-correlators.md)

## Proof depends on

- [Teleman's classification theorem for semisimple cohomological field theories](teleman-classification-of-semisimple-cohfts.md)
- [Eynard's intersection-number formula for topological recursion](../hurwitz-and-topological-recursion/eynard-tautological-intersection-formula-for-tr.md)
- [Airy spectral curve topological recursion and Witten–Kontsevich correlators](../hurwitz-and-topological-recursion/airy-spectral-curve-and-witten-kontsevich-correlators.md)

## Expansion

This frontier theorem is still to be expanded into modular steps:

- Laplace-transform dictionary converting the Givental $R$-matrix $R^{-1}(z)$ and propagator $V_R(z, w)$ into local $1$-forms $dy|_{U_i}$ and bidifferential $B|_{U_i \times U_j}$ (Dunin-Barkowski–Orantin–Shadrin–Spitz 2014, §2–§3);
- comparison of Eynard's graphical expansion of $\omega_{g,n}$ with the Givental–Teleman graph sum for $(R \cdot (T_R \cdot \omega))_{g,n}$ (Dunin-Barkowski–Orantin–Shadrin–Spitz 2014, Theorem 3.7 and Theorem 4.1);
- verification on the rank-$1$ Hodge-bundle CohFT ($\Omega_{g,n} = \Lambda_g^\vee(1)$) recovering the Lambert spectral curve and the Bouchard–Mariño / ELSV topological recursion (Dunin-Barkowski–Orantin–Shadrin–Spitz 2014, §5).

## Sources

- P. Dunin-Barkowski, N. Orantin, S. Shadrin, and L. Spitz, *Identification of the Givental formula with the spectral curve topological recursion procedure*, Comm. Math. Phys. 328 (2014), Theorem 3.7 and Theorem 4.1, pp. 669–700, [https://doi.org/10.1007/s00220-014-1887-2](https://doi.org/10.1007/s00220-014-1887-2).
- B. Eynard, *Invariants of spectral curves and intersection theory of moduli spaces of complex curves*, Commun. Number Theory Phys. 8 (2014), §4, pp. 541–588, [https://doi.org/10.4310/CNTP.2014.v8.n3.a4](https://doi.org/10.4310/CNTP.2014.v8.n3.a4).
