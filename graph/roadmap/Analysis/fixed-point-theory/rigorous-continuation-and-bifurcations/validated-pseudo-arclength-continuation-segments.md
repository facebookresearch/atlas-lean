# Validated pseudo-arclength continuation segments

To follow a branch of zeros of $F(X) = 0$ through folds, the parameter is treated as an unknown and the system is completed by the equation of a moving hyperplane that interpolates between the planes orthogonal to two approximate tangent vectors. Radii polynomials uniform in the step variable $s \in [0, 1]$ enclose a $C^\ell$ curve of zeros in a tube around a linear predictor, and one scalar inequality shows that this curve is regularly parametrized.

**Setting.** Let $q_1, q_2 > 0$, $\omega_0 = 1$, $\omega_k = k$ for $k \ge 1$, and let $\Omega^{q}$ be the space of real sequences with $\|\xi\|_q = \sup_{k \ge 0} \omega_k^q |\xi_k| < \infty$. Let $l_1 \ge 1$ and $l_2 \ge 0$, let $\mathcal{X} := \mathbb{R}^{l_1} \times \Omega^{q_1}$, with the components of $X = (p, \xi) \in \mathcal{X}$ indexed by $k \ge k_0 := -l_1$ (indices $k < 0$ for the parameters, with weight $\omega_k^{q_1} := 1$), and let $F : \mathcal{X} \to \mathbb{R}^{l_2} \times \Omega^{q_2}$ be of class $C^\ell$, $\ell \ge 1$. For $r > 0$ let $B(r) := [-r, r]^{l_1} \times \prod_{k \ge 0} [-r/\omega_k^{q_1}, r/\omega_k^{q_1}]$. For $X, X'$ in the space of real sequences indexed by $k \ge k_0$, at least one of which has only finitely many nonzero components, write $X \cdot X' := \sum_k X_k X'_k$, a finite sum. Let $\bar{X}_1, \dot{X}_0, \dot{X}_1 \in \mathcal{X}$ have only finitely many nonzero components, say all components with index $k \ge m$ equal to zero, let $\dot{X}_0 \ne 0$ and $\dot{X}_1 \ne 0$ with $\dot{X}_1 \cdot \dot{X}_0 \ge 0$, and let $\Delta_s > 0$.

**Predictor, planes and extended system (van den Berg–Lessard–Mischaikow, (21)–(24)).** For $s \in [0, 1]$ put

$$
X_s := \bar{X}_1 + s\,\Delta_s\,\dot{X}_1, \qquad X'_s := \dot{X}_0 + s\,(\dot{X}_1 - \dot{X}_0), \qquad E(s, X) := (X - X_s) \cdot X'_s ,
$$

Since $\dot{X}_0, \dot{X}_1 \ne 0$ and $\dot{X}_1 \cdot \dot{X}_0 \ge 0$, the normal $X'_s$ never vanishes for $s \in [0, 1]$, so $\Pi_s = \{X : E(s, X) = 0\}$ is a closed hyperplane through the predictor $X_s$. Define the extended map and its Newton-like operator

$$
\mathcal{F}(s, X) := \bigl(E(s, X),\ F(X)\bigr), \qquad T_s(X) := X - A\,\mathcal{F}(s, X),
$$

where $A : \mathbb{R}^{1 + l_2} \times \Omega^{q_2} \to \mathcal{X}$ is an injective bounded linear operator (in practice an approximate inverse of $D_X \mathcal{F}(0, \bar{X}_1)$).

**Theorem (van den Berg–Lessard–Mischaikow, Section 3.2 and Lemma 10).** Let $r_1 > 0$ and $M \ge 1$, and suppose there are numbers $Y_k, Z_k \ge 0$ ($k_0 \le k < M$) and $\hat{Z}_M > 0$ such that, with $Y_k := 0$ and $Z_k := \hat{Z}_M (M/k)^{q_1}$ for $k \ge M$, for every $s \in [0, 1]$ and every $k \ge k_0$,

$$
\bigl|[T_s(X_s) - X_s]_k\bigr| \le Y_k, \qquad \sup_{b, c \in B(r_1)} \bigl|[DT_s(X_s + b)\, c]_k\bigr| \le Z_k ,
$$

and that the radii polynomials of [Uniform radii polynomials for rigorous parameter continuation](uniform-radii-polynomials-for-parameter-continuation.md) evaluated at $(r_1, \Delta_s)$ are negative: $Y_k + Z_k - r_1/\omega_k^{q_1} < 0$ for $k_0 \le k < M$ and $\hat{Z}_M - r_1/\omega_M^{q_1} < 0$. Then:

1. For every $s \in [0, 1]$ the set $X_s + B(r_1)$ contains exactly one zero $\tilde{X}_1(s)$ of $\mathcal{F}(s, \cdot)$, and $s \mapsto \tilde{X}_1(s)$ is of class $C^\ell$; thus $\mathcal{C} := \{\tilde{X}_1(s) : s \in [0, 1]\}$ consists of zeros of $F$.
2. Put

$$
\kappa_1 := \sum_{k = k_0}^{-1} \bigl|(\dot{X}_1 - \dot{X}_0)_k\bigr| + \sum_{k = 0}^{m - 1} \frac{\bigl|(\dot{X}_1 - \dot{X}_0)_k\bigr|}{\omega_k^{q_1}}, \qquad \kappa_2 := \min\{\dot{X}_1 \cdot \dot{X}_0,\ \dot{X}_1 \cdot \dot{X}_1\}.
$$

If $\kappa_1 r_1 < \Delta_s \kappa_2$, then $\frac{d}{ds}\tilde{X}_1(s) \ne 0$ for every $s \in [0, 1]$, so $\mathcal{C}$ is a smooth curve.

Near a generic fold of the branch, $D_X \mathcal{F}$ stays invertible although $D_x F$ with respect to the state variables alone is singular, which is why the extended system can be contracted there.

## Depends on

- [Uniform radii polynomials for rigorous parameter continuation](uniform-radii-polynomials-for-parameter-continuation.md)

## Proof depends on

- [Uniform radii polynomials for rigorous parameter continuation](uniform-radii-polynomials-for-parameter-continuation.md)
- [Implicit function theorem on open product neighbourhoods](../../not-yet-classified/exists-unique-implicit-graph.md)

## Sources

- J. B. van den Berg, J.-P. Lessard, and K. Mischaikow, *Global smooth solution curves using rigorous branch following*, Math. Comp. 79(271) (2010), 1565–1584, Section 1.2, Section 3.1 and Section 3.2, (21)–(26), Lemma 10 with its proof, [DOI:10.1090/S0025-5718-10-02325-2](https://doi.org/10.1090/S0025-5718-10-02325-2). Numbering follows the authors' version of the article.
