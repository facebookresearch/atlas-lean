# Lieb–Oxford inequality

The indirect Coulomb energy of any $N$-particle state with a Lebesgue density is bounded below by $-1.58\int\rho^{4/3}$; $1.58$ is an admissible constant, and the best constant is known to exceed $1.44$.

Let $N\ge1$ and let $\mathbb P$ be a symmetric probability measure on $(\mathbb R^3)^N$ whose one-particle marginal satisfies $N(\pi_1)_\#\mathbb P=\rho\,dx$ for a function $\rho\in L^1\cap L^{4/3}(\mathbb R^3)$ with finite direct term $D(\rho)=\frac12\iint\rho(x)\rho(y)|x-y|^{-1}dx\,dy$. Its indirect energy is

$$
\mathcal E_{\mathrm{ind}}[\mathbb P]=\int\sum_{1\le j<k\le N}\frac{1}{|x_j-x_k|}\,d\mathbb P(x_1,\dots,x_N)-D(\rho)\in(-\infty,+\infty],
$$

where the pair integral may be $+\infty$. Then

$$
\mathcal E_{\mathrm{ind}}[\mathbb P]\ge-1.58\int_{\mathbb R^3}\rho(x)^{4/3}\,dx .
$$

It applies to quantum states through $\mathbb P=\sum_{\sigma}|\Psi(x_1,\sigma_1,\dots,x_N,\sigma_N)|^2dx$. Equivalently the best constant $c_{\mathrm{LO}}$ satisfies $c_{\mathrm{LO}}\le1.58$; it also satisfies $c_{\mathrm{LO}}\ge1.44$. Lieb first proved such a bound with constant $8.52$ (1979), and Lieb and Oxford improved it to $1.68$ (1981).

## Context

Research (established). The inequality is an exact constraint built into non-empirical exchange-correlation functionals such as PBE and SCAN. Determining the optimal constant is a separate open problem, recorded on the page of the optimal Lieb–Oxford constant in this field.

## Depends on

- [Indirect Coulomb energy of a state](indirect-coulomb-energy.md): marginal and energy conventions
- [Real power of a real number](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md): density exponent $4/3$

## Proof depends on

- [Indirect Coulomb energy at fixed density](fixed-density-indirect-energy.md): infimum over states

## Expansion

- Define the Coulomb integral $D(\nu_1, \nu_2) = \frac{1}{2} \iint_{\mathbb{R}^3 \times \mathbb{R}^3} |x - y|^{-1}\,d\nu_1(x)\,d\nu_2(y) \in [0, \infty]$ of two finite nonnegative measures $\nu_1, \nu_2$ on $\mathbb{R}^3$. It can be infinite ($\delta_0$ has infinite self-energy); it is a scalar product only on measures of finite energy, to which it extends by bilinearity for signed measures (Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, p. 6).
- Define for radial probability measures $\mu, \nu$ on $\mathbb{R}^3$ the smearing-error kernel $\Phi_{\mu\nu}(a, b) = a^3 b^3 \bigl(1 - \iint |e_1 + u/a - v/b|^{-1} d\mu(u)\,d\nu(v)\bigr)$ for $a, b > 0$, and extend it by $0$ to the axes $a = 0$ and $b = 0$, using $0 \le \Phi_{\mu\nu}(a, b) \le a^3 b^3$ (Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, Equation (19), p. 8).
- Define the symmetrized kernel $\Psi_{\mu\nu} = \Phi_{\mu\nu} + \Phi_{\nu\mu} - \Phi_{\nu\nu}$ on $[0, \infty)^2$ (Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, Equation (22), p. 8).
- Define the admissible function class $\mathcal{F}_{\mu\nu} = \{f \in C^0(\mathbb{R}_+, \mathbb{R}_+) : \Psi_{\mu\nu}(a, b) \le f(a) + f(b)\text{ for all }a, b \in \mathbb{R}_+\}$ (Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, Equation (24), p. 9).
- Define the variational functional $I(\mu, \nu) = \inf_{f \in \mathcal{F}_{\mu\nu}} \int_{\mathbb{R}^3} |z|^{-7} f(|z|)\,dz$ (Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, Equation (25), p. 9).
- Prove Newton's theorem for radial probability measures on $\mathbb{R}^3$: for any radial probability measures $\nu_1, \nu_2$ centered at $R_1, R_2 \in \mathbb{R}^3$, $2 D(\nu_1, \nu_2) \le 2 D(\nu_1, \delta_{R_2}) \le |R_1 - R_2|^{-1}$, where the right side is $+\infty$ if $R_1 = R_2$ (stated without proof in Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, Equation (14), p. 6).
- Prove that the Coulomb self-energy satisfies $D(\eta, \eta) \ge 0$ for every finite signed measure $\eta$ on $\mathbb{R}^3$ with finite Coulomb energy (used without proof in Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, p. 7).
- Prove Onsager's inequality: for finite signed measures $f, \eta$ on $\mathbb{R}^3$ with finite Coulomb energy, $D(f, f) \ge -D(\eta, \eta) + 2 D(\eta, f)$ (Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, p. 7).
- Prove that the best Lieb–Oxford constant $c_{\mathrm{LO}} = \sup_{\rho} (-\mathcal{E}_{\mathrm{ind}}[\rho] / \int \rho^{4/3})$, the supremum being over the densities $\rho \ge 0$ of the [fixed-density page](fixed-density-indirect-energy.md), with $\int \rho$ a positive integer, $\rho \in L^1 \cap L^{4/3}(\mathbb{R}^3)$ and finite direct term, satisfies $c_{\mathrm{LO}} \le \frac{3}{2} \inf_{\mu, \nu} (2 I(\mu, \nu) D(\mu, \mu)^2)^{1/3}$ over all radial probability measures $\mu, \nu$ on $\mathbb{R}^3$ with $D(\mu, \mu) < \infty$ (Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 2, Theorem 1, Equation (26), p. 9).
- Prove that there exist radial probability measures $\mu, \nu$ on $\mathbb{R}^3$ with $D(\mu, \mu) < \infty$ satisfying $\frac{3}{2} (2 I(\mu, \nu) D(\mu, \mu)^2)^{1/3} \le 1.58$ (stated without proof in Lewin, Lieb, and Seiringer 2022, arXiv:2203.12473v3, Section 5, Figure 3, Table 4, and Equation (79), p. 28).

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Improved Lieb-Oxford bound on the indirect and exchange energies*, Lett. Math. Phys. (2022); numbers from arXiv:2203.12473v3, §1, Eqs. (1)–(4), (7) and (8), Theorem 1, Eq. (26), and §5, Eq. (79). <https://arxiv.org/abs/2203.12473v3>
- Elliott H. Lieb, *A lower bound for Coulomb energies*, Phys. Lett. A 70 (1979) 444–446 (constant 8.52), and Elliott H. Lieb and Stephen Oxford, *Improved lower bound on the indirect Coulomb energy*, Int. J. Quantum Chem. 19 (1981) 427–439 (constant 1.68), as cited in the preceding source and in Lieb's publication list. [web.math.princeton.edu/~lieb/publications.html](https://web.math.princeton.edu/~lieb/publications.html)
