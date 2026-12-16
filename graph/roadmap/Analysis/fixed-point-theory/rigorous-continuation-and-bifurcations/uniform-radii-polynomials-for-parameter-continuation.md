# Uniform radii polynomials for rigorous parameter continuation

In validated parameter continuation, the defect and derivative bounds for the Newton-like map $T_\nu(x) = x - Af(\nu, x)$, centred at the first-order predictor $x_\nu = \bar{x} + (\nu - \nu_0)\dot{x}$, are built as polynomials in $r$ and $|\nu - \nu_0|$ with nonnegative coefficients; negativity of finitely many radii polynomials at one pair $(r, \Delta_\nu)$ then yields a whole $C^\ell$ branch of zeros over $[\nu_0 - \Delta_\nu, \nu_0 + \Delta_\nu]$, unique in an explicit tube.

**Setting.** Let $q_1, q_2 > 0$, put $\omega_0 = 1$ and $\omega_k = k$ for $k \ge 1$, and let $\Omega^{q}$ be the Banach space of real sequences $\xi = (\xi_k)_{k \ge 0}$ with $\|\xi\|_q := \sup_{k \ge 0} \omega_k^q |\xi_k| < \infty$. Let $l_1 \ge 1$, $l_2 \ge 0$, let $\Phi := \mathbb{R}^{l_1 - 1} \times \Omega^{q_1}$ with $\|x\|_\Phi := \max(|p_2|, \dots, |p_{l_1}|, \|\xi\|_{q_1})$ for $x = (p_2, \dots, p_{l_1}, \xi)$, and index the components of $x$ by $k \ge k_0 := 1 - l_1$, the indices $k_0 \le k < 0$ standing for $p_2, \dots, p_{l_1}$ (with weight $\omega_k^{q_1} := 1$) and $k \ge 0$ for $\xi_k$. For $r > 0$ let

$$
B(r) := [-r, r]^{l_1 - 1} \times \prod_{k \ge 0} \Bigl[-\frac{r}{\omega_k^{q_1}}, \frac{r}{\omega_k^{q_1}}\Bigr],
$$

the closed ball of radius $r$ about $0$ in $\Phi$. Let $f : \mathbb{R} \times \Phi \to \mathbb{R}^{l_2} \times \Omega^{q_2}$ be of class $C^\ell$ for some $\ell \ge 1$, let $A : \mathbb{R}^{l_2} \times \Omega^{q_2} \to \Phi$ be a bijective bounded linear operator, and put $T_\nu(x) := x - Af(\nu, x)$. Fix $\nu_0 \in \mathbb{R}$, $\bar{x}, \dot{x} \in \Phi$, a step $\Delta_\nu > 0$ and an integer $M \ge 1$, and write $x_\nu := \bar{x} + (\nu - \nu_0)\dot{x}$.

**Bounds.** Suppose there are polynomials $Y_k(t)$ and $Z_k(r, t)$ in $r \ge 0$ and $t \ge 0$ with nonnegative coefficients ($k_0 \le k < M$), and a polynomial $\hat{Z}_M(r, t) > 0$ with nonnegative coefficients, such that, setting $Y_k := 0$ and $Z_k := \hat{Z}_M (M/k)^{q_1}$ for $k \ge M$, for every $\nu$ with $|\nu - \nu_0| \le \Delta_\nu$ and every $k \ge k_0$,

$$
\bigl|[T_\nu(x_\nu) - x_\nu]_k\bigr| \le Y_k(|\nu - \nu_0|), \qquad \sup_{b, c \in B(r)} \bigl|[DT_\nu(x_\nu + b)\, c]_k\bigr| \le Z_k(r, |\nu - \nu_0|).
$$

**Radii polynomials (van den Berg–Lessard–Mischaikow, Definition 6).**

$$
p_k(r, t) := Y_k(t) + Z_k(r, t) - \frac{r}{\omega_k^{q_1}} \quad (k_0 \le k < M), \qquad p_M(r, t) := \hat{Z}_M(r, t) - \frac{r}{\omega_M^{q_1}} .
$$

Each $p_k$ is nondecreasing in $t \ge 0$ and convex in $r \ge 0$.

**Theorem (van den Berg–Lessard–Mischaikow, Lemmas 5 and 7).** If $p_k(r, \Delta_\nu) < 0$ for every $k = k_0, \dots, M$, then:

1. for every $\nu$ with $|\nu - \nu_0| \le \Delta_\nu$, the map $T_\nu$ sends $x_\nu + B(r)$ into itself and is a contraction there, and $f(\nu, \cdot)$ has exactly one zero $\tilde{x}(\nu)$ in $x_\nu + B(r)$, which lies in the interior of that ball;
2. the map $\nu \mapsto \tilde{x}(\nu)$ is of class $C^\ell$ from $[\nu_0 - \Delta_\nu, \nu_0 + \Delta_\nu]$ to $\Phi$, and the points $(\nu, \tilde{x}(\nu))$ are the only zeros of $f$ in the tube $\{(\nu, x) : |\nu - \nu_0| \le \Delta_\nu,\ x - x_\nu \in B(r)\}$.

The source states the setting with $\xi_k \in \mathbb{R}$ and notes that vector-valued coefficients $\xi_k \in \mathbb{R}^n$ are handled by componentwise comparison.

## Depends on

None.

## Proof depends on

- [Fixed points of maps contracting on a complete invariant set](../banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)

## Sources

- J. B. van den Berg, J.-P. Lessard, and K. Mischaikow, *Global smooth solution curves using rigorous branch following*, Math. Comp. 79(271) (2010), 1565–1584, Section 1.1, (3)–(5) and (12)–(15), and Section 2, (16)–(20), Lemma 5, Definition 6 and Lemma 7 with its proof, [DOI:10.1090/S0025-5718-10-02325-2](https://doi.org/10.1090/S0025-5718-10-02325-2). Numbering follows the authors' version of the article.
