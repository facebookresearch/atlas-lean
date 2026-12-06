# SL_n(Z) is a nonuniform lattice in SL_n(R)

For every integer $n \ge 2$, the integer unimodular group $\mathrm{SL}_n(\mathbb{Z})$ is a discrete, finite-covolume, non-cocompact (nonuniform) irreducible lattice in $\mathrm{SL}_n(\mathbb{R})$.

**Theorem (Minkowski; Siegel; Borel).** For every integer $n \ge 2$:

1. $\mathrm{SL}_n(\mathbb{Z})$ is a discrete subgroup of $\mathrm{SL}_n(\mathbb{R})$ whose quotient $\mathrm{SL}_n(\mathbb{R}) / \mathrm{SL}_n(\mathbb{Z})$ has finite Haar measure; specifically, under the Siegel normalization induced by Lebesgue measure on $\mathbb{R}^{n^2}$ via the hypersurface $\det = 1$ (Siegel, 1945),

    $$
    \operatorname{vol}\bigl(\mathrm{SL}_n(\mathbb{R}) / \mathrm{SL}_n(\mathbb{Z})\bigr) = \prod_{k=2}^{n} \zeta(k) < \infty.
    $$

2. $\mathrm{SL}_n(\mathbb{R}) / \mathrm{SL}_n(\mathbb{Z})$ is noncompact (for instance, the sequence of diagonal matrices $g_m = \operatorname{diag}(m^{-1}, m, 1, \dots, 1)$ sends the standard basis vector $e_1 \in \mathbb{Z}^n \setminus \{0\}$ to $m^{-1} e_1 \to 0$, escaping every compact subset by Mahler's compactness criterion; equivalently $\mathrm{SL}_n(\mathbb{Z})$ contains nontrivial unipotent elements).

3. Since $\mathrm{SL}_n(\mathbb{R})$ is connected, simple, and has finite center $\{\pm I\}$ (trivial for odd $n$), $\mathrm{SL}_n(\mathbb{Z})$ is an irreducible nonuniform lattice in $\mathrm{SL}_n(\mathbb{R})$.

**Proof outline (Siegel reduction).** Using the Iwasawa decomposition $\mathrm{SL}_n(\mathbb{R}) = K A N$ ($K = \mathrm{SO}(n)$, $A$ positive diagonal of determinant $1$, $N$ upper unitriangular), define the **Siegel set** $\mathfrak{S}_{t, u} = K A_t N_u$, where $A_t$ consists of diagonal matrices $\operatorname{diag}(a_1, \dots, a_n) \in A$ with $a_i / a_{i+1} \le t$ and $N_u = \{(n_{ij}) \in N : |n_{ij}| \le u\}$. By Hermite–Minkowski lattice reduction, for $t \ge 2/\sqrt{3}$ and $u \ge 1/2$, every $g \in \mathrm{SL}_n(\mathbb{R})$ has a right translate $g \gamma \in \mathfrak{S}_{t, u}$ ($\gamma \in \mathrm{SL}_n(\mathbb{Z})$), giving $\mathrm{SL}_n(\mathbb{R}) = \mathfrak{S}_{t, u} \Gamma$ for $\Gamma = \mathrm{SL}_n(\mathbb{Z})$. In Iwasawa coordinates, the Haar measure on $\mathrm{SL}_n(\mathbb{R}) = K A N$ is $d\mu = dk \cdot a^{2\rho} \, da \, dn$, where the modular density is

$$
a^{2\rho} = \prod_{i=1}^{n-1} \left(\frac{a_i}{a_{i+1}}\right)^{i(n - i)}.
$$

Since every exponent $i(n - i) \ge 1$ is strictly positive, $a^{2\rho}$ vanishes rapidly as the simple-root ratios $r_i = a_i / a_{i+1} \to 0$ on $(0, t]^{n-1}$, so the integral over $A_t$ converges: $\int_0^t r_i^{i(n-i) - 1} \, dr_i < \infty$. Because $K$ and $N_u$ are compact, $\mu(\mathfrak{S}_{t, u}) < \infty$, proving $\mu(G / \Gamma) \le \mu(\mathfrak{S}_{t, u}) < \infty$.

## Depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)
- [Subgroup](../../../group-basics/subgroup.md)

## Proof depends on

- [Lattices in locally compact and Lie groups](lattices-in-locally-compact-and-lie-groups.md)

## Sources

- Carl Ludwig Siegel, *A mean value theorem in geometry of numbers*, Annals of Mathematics 46 (1945), 340–347, [DOI 10.2307/1969027](https://doi.org/10.2307/1969027).
- Armand Borel, *Introduction aux groupes arithmétiques*, Hermann, Paris, 1969, Section 1.
- M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik und ihrer Grenzgebiete 68, Springer, 1972, [DOI 10.1007/978-3-642-86426-1](https://doi.org/10.1007/978-3-642-86426-1), Chapter X.
- Dave Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, ISBN 978-0-9865716-0-2, [publisher](https://deductivepress.ca/), Chapter 1 (Section 1.4).
