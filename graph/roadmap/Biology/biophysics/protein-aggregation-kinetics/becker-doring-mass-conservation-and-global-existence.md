# Global existence and mass conservation for the Becker–Döring equations

Under at most linear growth of the monomer-attachment rates ($a_\ell = O(\ell)$), any nonnegative initial cluster distribution with finite total mass generates a global nonnegative solution of the Becker–Döring equations that conserves total mass for all positive times.

**Theorem (Ball–Carr–Penrose).** Let $a_\ell > 0$ ($\ell \ge 1$) and $b_\ell > 0$ ($\ell \ge 2$) be Becker–Döring rate constants satisfying the linear attachment growth bound $a_\ell \le K \ell$ for all $\ell \ge 1$ and a constant $K > 0$ (the page assumes $a_\ell > 0$ and $b_\ell > 0$; the source allows nonnegative constants in Sections 1–3). Let

$$
X^+ = \left\{ c = (c_\ell)_{\ell \ge 1} : c_\ell \ge 0 \text{ for all } \ell \ge 1 \text{ and } \sum_{\ell=1}^\infty \ell c_\ell < \infty \right\}
$$

be the cone of finite-mass nonnegative distributions. Then for every initial datum $c(0) \in X^+$ with total mass $\rho = \sum_{\ell=1}^\infty \ell c_\ell(0) < \infty$:

**1. (Global existence and mass conservation.)** There exists a global solution $c \colon [0, \infty) \to X^+$ of the Becker–Döring equations in integral form (with $\int_0^T \sum_{\ell=1}^\infty a_\ell c_1(t) c_\ell(t)\, dt < \infty$ and $\int_0^T \sum_{\ell=2}^\infty b_\ell c_\ell(t)\, dt < \infty$ for every $T > 0$) satisfying exact mass conservation for all $t \ge 0$:

$$
\sum_{\ell=1}^\infty \ell\, c_\ell(t) = \sum_{\ell=1}^\infty \ell\, c_\ell(0) = \rho.
$$

**2. (Uniqueness.)** The solution is unique if either $c(0)$ has finite second moment $\sum_{\ell=1}^\infty \ell^2 c_\ell(0) < \infty$, or the rates satisfy sublinear growth $a_\ell \le K \ell^{1/2}$ ($\ell \ge 1$) and $b_\ell \le K \ell^{1/2}$ ($\ell \ge 2$).

## Depends on

- [Becker–Döring cluster-size coagulation-fragmentation equations](becker-doring-cluster-equations.md)

## Proof depends on

- [Becker–Döring cluster-size coagulation-fragmentation equations](becker-doring-cluster-equations.md)

## Sources

- J. M. Ball, J. Carr, and O. Penrose, "The Becker–Döring cluster equations: basic properties and asymptotic behaviour of solutions", *Communications in Mathematical Physics* 104 (1986), 657–692, Corollary 2.3, Corollary 2.6, Theorem 3.6, and Theorem 3.7, [doi:10.1007/BF01211070](https://doi.org/10.1007/BF01211070).
