# Eynard–Orantin topological recursion

Given a regular spectral curve $(\Sigma, x, y, B)$, Eynard–Orantin topological recursion inductively defines meromorphic multidifferentials $\omega_{g,n}(z_1, \dots, z_n)$ for all $2g - 2 + n > 0$ by taking residues against the recursion kernel $K_a(z_0, z)$ at all ramification points $a \in \mathcal{R}$.

Start from the unstable base data $\omega_{0,1}(z) := y(z)\,dx(z)$ and $\omega_{0,2}(z_1, z_2) := B(z_1, z_2)$. Near each simple ramification point $a \in \mathcal{R}$ with local Galois involution $\sigma_a$, define the **recursion kernel** (a $1$-form in $z_0 \in \Sigma$ and a vector field / inverse $1$-form in $z \in U_a$):

$$K_a(z_0, z) := \frac{\frac{1}{2} \int_{\sigma_a(z)}^z B(z_0, \cdot)}{\omega_{0,1}(z) - \omega_{0,1}(\sigma_a(z))} = \frac{\frac{1}{2} \int_{\sigma_a(z)}^z B(z_0, \cdot)}{(y(z) - y(\sigma_a(z)))\, dx(z)}.$$

Since $dy(a) \ne 0$ and $dx$ has a simple zero at $a$, the denominator $(y(z) - y(\sigma_a(z)))\,dx(z)$ vanishes to order $2$ at $z = a$, while the numerator vanishes to order $1$, so $K_a(z_0, z)$ has a simple pole at $z = a$. For every $(g, n)$ with $2g - 2 + (n + 1) > 0$ and $I = (z_1, \dots, z_n)$, the **Eynard–Orantin topological recursion** defines

$$\omega_{g,n+1}(z_0, I) := \sum_{a \in \mathcal{R}} \operatorname{Res}_{z = a} K_a(z_0, z) \left[ \omega_{g-1, n+2}(z, \sigma_a(z), I) + \sum_{\substack{g_1 + g_2 = g \\ J \sqcup K = I}}^{\text{no }(0,1)} \omega_{g_1, |J|+1}(z, J) \, \omega_{g_2, |K|+1}(\sigma_a(z), K) \right],$$

where the superscript excludes terms containing $\omega_{0,1}$ (i.e., $(g_1, |J|) = (0, 0)$ or $(g_2, |K|) = (0, 0)$), and $\omega_{-1, n} := 0$. Every term inside the brackets has strictly smaller Euler index $2g' - 2 + n'$, so $\omega_{g,n}$ is uniquely determined by induction on $2g - 2 + n \ge 1$.

## Depends on

- [Eynard–Orantin spectral curve](eynard-orantin-spectral-curve.md)

## Proof depends on

- [Eynard–Orantin spectral curve](eynard-orantin-spectral-curve.md)

## Sources

- B. Eynard and N. Orantin, *Invariants of algebraic curves and topological expansion*, Commun. Number Theory Phys. 1 (2007), §4.2, Definition 4.2, pp. 363–369, [https://doi.org/10.4310/CNTP.2007.v1.n2.a4](https://doi.org/10.4310/CNTP.2007.v1.n2.a4).
- B. Eynard, *Counting Surfaces*, Birkhäuser, 2016, Chapter 5, §5.2, pp. 196–205, [https://doi.org/10.1007/978-3-7643-8797-6](https://doi.org/10.1007/978-3-7643-8797-6).
