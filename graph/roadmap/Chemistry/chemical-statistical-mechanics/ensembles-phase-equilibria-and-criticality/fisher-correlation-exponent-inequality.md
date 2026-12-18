# Fisher Inequality for Correlation Exponents

If the pair correlation of a ferromagnet above criticality is bounded by a critical power law with exponent $\eta$ cut off on the scale of the correlation length, then the susceptibility grows at most like the correlation length to the power $2 - \eta$, so that $\gamma \le (2 - \eta)\nu$.

Let $d \ge 1$, $T_c \in \mathbb{R}$ and $t_0 > 0$. For each $T \in (T_c, T_c + t_0)$ let $G_T : \mathbb{Z}^d \to [0, \infty)$ be the pair correlation function, assume the susceptibility $\chi(T) = \sum_{x \in \mathbb{Z}^d} G_T(x)$ is finite, and let $\xi(T) \in [1, \infty)$ be a correlation length with $\xi(T) \to \infty$ as $T \downarrow T_c$. Assume there are constants $D > 0$ and $\eta < 2$ and a nonincreasing function $\Psi : [0, \infty) \to [0, 1]$ with

$$
I_\Psi = \int_0^\infty s^{1 - \eta} \Psi(s) \, ds < \infty
$$

such that, for all $T \in (T_c, T_c + t_0)$, $G_T(0) \le D$ and, with $|x|$ the Euclidean norm,

$$
G_T(x) \le D \, |x|^{-(d - 2 + \eta)} \, \Psi\big( |x| / \xi(T) \big) \qquad (x \neq 0) .
$$

Then there is a constant $K$, depending only on $d$, $\eta$, $D$ and $I_\Psi$, with $\chi(T) \le K \, \xi(T)^{2 - \eta}$ for all $T \in (T_c, T_c + t_0)$. Consequently, if the exponents

$$
\gamma = \lim_{T \downarrow T_c} \frac{\log \chi(T)}{\log (1/(T - T_c))}, \qquad \nu = \lim_{T \downarrow T_c} \frac{\log \xi(T)}{\log (1/(T - T_c))}
$$

exist in $\mathbb{R}$, then $\gamma \le (2 - \eta) \nu$.

## Context

Fisher's inequality is one of the rigorous scaling inequalities linking critical exponents of fluids and magnets; equality $\gamma = (2 - \eta)\nu$ is the scaling law observed in the Ising universality classes. It shows how the decay of the critical two-point function controls the divergence of the compressibility or susceptibility near a critical point.

## Depends on

None.

## Proof depends on

None.

## Expansion

Decompose $\mathbb{Z}^d \setminus \{0\}$ into dyadic shells $2^k \le |x| < 2^{k+1}$, each containing at most $c_d 2^{kd}$ points. On a shell, monotonicity of $\Psi$ bounds the contribution by $c 2^{k(2 - \eta)} \Psi(2^k / \xi)$, which is at most a constant times $\int_{2^{k-1}}^{2^k} s^{1 - \eta} \Psi(s / \xi) \, ds$. Summing over $k \ge 0$ gives $\sum_{x \neq 0} G_T(x) \le c' \xi^{2 - \eta} I_\Psi$ after the substitution $s = \xi u$, and $G_T(0) \le D \le D \xi^{2 - \eta}$ because $\xi \ge 1$ and $\eta < 2$. Taking logarithms in $\chi \le K \xi^{2 - \eta}$ and dividing by $\log(1/(T - T_c)) \to \infty$ gives the exponent inequality. Prerequisites are lattice-point counting in Euclidean shells, comparison of dyadic sums with integrals for monotone functions, and the limit manipulation for logarithmic exponent definitions.

## Sources

- [M. E. Fisher, Rigorous inequalities for critical-point correlation exponents, Phys. Rev. 180 (1969) 594-600](https://doi.org/10.1103/PhysRev.180.594)
