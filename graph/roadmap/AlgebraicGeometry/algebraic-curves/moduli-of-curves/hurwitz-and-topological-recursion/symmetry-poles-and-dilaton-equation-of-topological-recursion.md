# Symmetry, pole structure, and dilaton equation for topological recursion correlators

For every regular Eynard–Orantin spectral curve $(\Sigma, x, y, B)$ and all $2g - 2 + n > 0$, the recursively defined multidifferentials $\omega_{g,n}(z_1, \dots, z_n)$ are symmetric in all $n$ arguments, have poles exclusively at the ramification points with vanishing residues, and obey the dilaton equation.

**Theorem (Eynard–Orantin 2007).** For all $g \ge 0$ and $n \ge 1$ with $2g - 2 + n > 0$:

1. **Total symmetry**: although the recursion treats $z_0$ asymmetrically, $\omega_{g,n}(z_1, \dots, z_n)$ is invariant under every permutation of $(z_1, \dots, z_n)$;
2. **Pole structure and vanishing residues**: as a meromorphic $1$-form in each variable $z_i$, $\omega_{g,n}$ is holomorphic on $\Sigma \setminus \mathcal{R}$, has poles of order at most $6g - 4 + 2n$ at each ramification point $a \in \mathcal{R}$, and has zero residue at every $a \in \mathcal{R}$: $\operatorname{Res}_{z_i = a} \omega_{g,n}(z_1, \dots, z_n) = 0$;
3. **Linear and quadratic loop equations**: for each $a \in \mathcal{R}$ and $I = (z_1, \dots, z_n)$, the linear sum $\omega_{g,n+1}(z, I) + \omega_{g,n+1}(\sigma_a(z), I)$ is holomorphic at $z = a$, and the full quadratic expression (including the two $\omega_{0,1}$ terms)

$$Q_{g,n+1}(z; I) := \omega_{g-1,n+2}(z, \sigma_a(z), I) + \sum_{\substack{g_1 + g_2 = g \\ J \sqcup K = I}} \omega_{g_1, |J|+1}(z, J)\, \omega_{g_2, |K|+1}(\sigma_a(z), K)$$

is holomorphic at $z = a$ with a zero of order at least $2$ in a local coordinate $\zeta$ centered at $a$, i.e., $Q_{g,n+1}(z; I) / (dx(z))^2$ is holomorphic at $z = a$;
4. **Dilaton equation**: letting $\Phi_a$ be any local primitive of $\omega_{0,1} = y\,dx$ near $a \in \mathcal{R}$ (with $\Phi_a(a) = 0$),

$$\sum_{a \in \mathcal{R}} \operatorname{Res}_{z = a} \Phi_a(z) \, \omega_{g,n+1}(z, z_1, \dots, z_n) = (2 - 2g - n) \, \omega_{g,n}(z_1, \dots, z_n),$$

which also defines the free energies $F_g := \frac{1}{2 - 2g} \sum_{a \in \mathcal{R}} \operatorname{Res}_{z = a} \Phi_a(z) \, \omega_{g,1}(z)$ for $g \ge 2$.

## Depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)

## Proof depends on

- [Eynard–Orantin topological recursion](eynard-orantin-topological-recursion.md)

## Sources

- B. Eynard and N. Orantin, *Invariants of algebraic curves and topological expansion*, Commun. Number Theory Phys. 1 (2007), §4.2, Theorem 4.1–Theorem 4.7, pp. 366–380, [https://doi.org/10.4310/CNTP.2007.v1.n2.a4](https://doi.org/10.4310/CNTP.2007.v1.n2.a4).
- B. Eynard, *Counting Surfaces*, Birkhäuser, 2016, Chapter 5, Theorem 5.2.1–5.2.3, pp. 205–218, [https://doi.org/10.1007/978-3-7643-8797-6](https://doi.org/10.1007/978-3-7643-8797-6).
