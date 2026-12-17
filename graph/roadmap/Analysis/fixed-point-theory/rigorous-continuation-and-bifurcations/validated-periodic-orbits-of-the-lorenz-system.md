# Validated periodic orbits of the Lorenz system in a weighted Fourier space

Writing a periodic orbit of the Lorenz system as an unknown frequency together with bilateral Fourier coefficients in the weighted space $\ell^1_\nu$, and adding a truncated phase condition, turns the orbit into a zero of a map $F$; negativity of the four radii polynomials at one radius encloses a unique exact zero in an explicit $\ell^1_\nu$-ball, and a proof at $\nu > 1$ gives a strip of analyticity. This is the periodic, bilateral-Fourier instance of the [radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md), distinct from the Chebyshev boundary-value formulation of [Validated Chebyshev radii-polynomial error bound for periodic orbits](../radii-polynomial-and-pde-cap/validated-spectral-chebyshev-truncation-error-bound.md).

**Setting.** Fix $\sigma, \rho, \beta \in \mathbb{R}$ and consider the Lorenz system

$$
u_1' = \sigma(u_2 - u_1), \qquad u_2' = \rho u_1 - u_2 - u_1 u_3, \qquad u_3' = u_1 u_2 - \beta u_3 .
$$

For $\nu \ge 1$ let $\ell^1_\nu$ be the Banach space of two-sided complex sequences (sequences of [Fourier coefficients](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md)) $a = (a_k)_{k \in \mathbb{Z}}$ with $a_{-k} = \overline{a_k}$ for all $k$ and $\|a\|_\nu := \sum_{k \in \mathbb{Z}} |a_k| \nu^{|k|} < \infty$, a Banach algebra under the convolution $(a * b)_k = \sum_{k_1 + k_2 = k} a_{k_1} b_{k_2}$. The unknown is $x = (\omega, a_1, a_2, a_3) \in X := \mathbb{R} \times (\ell^1_\nu)^3$, with $\|x\|_X := \max(|\omega|, \|a_1\|_\nu, \|a_2\|_\nu, \|a_3\|_\nu)$, standing, when $\omega \ne 0$, for the $2\pi/|\omega|$-periodic functions $u_j(t) = \sum_{k \in \mathbb{Z}} (a_j)_k e^{i\omega k t}$. Fix $k_0 \in \mathbb{N}$, $\bar{\gamma}_0 \in \mathbb{R}^3$ and $\dot{\gamma}_0 \in \mathbb{R}^3$, and define $F(x) = (F_0(x), F_1(x), F_2(x), F_3(x))$ by the truncated phase condition

$$
F_0(x) := \dot{\gamma}_0 \cdot \bar{\gamma}_0 - \sum_{|k| \le k_0} \bigl(\dot{\gamma}_{0,1} (a_1)_k + \dot{\gamma}_{0,2} (a_2)_k + \dot{\gamma}_{0,3} (a_3)_k\bigr)
$$

and, for $k \in \mathbb{Z}$, the Fourier coefficients of the vector field equations

$$
(F_1(x))_k := -i\omega k (a_1)_k + \sigma\bigl((a_2)_k - (a_1)_k\bigr), \quad (F_2(x))_k := -i\omega k (a_2)_k + \rho (a_1)_k - (a_2)_k - (a_1 * a_3)_k, \quad (F_3(x))_k := -i\omega k (a_3)_k - \beta (a_3)_k + (a_1 * a_2)_k .
$$

$F$ does not map $X$ into itself, since $a \mapsto (k a_k)_k$ is unbounded on $\ell^1_\nu$.

**Theorem (Hungria–Lessard–Mireles James, Section 3, Propositions 1 and 2, and Section 4).** Let $\bar{x} = (\bar{\omega}, \bar{a}_1, \bar{a}_2, \bar{a}_3) \in X$ have finitely many nonzero Fourier coefficients, and let $A$ be an injective linear operator defined on a vector space of sequences that contains $F(X)$, such that $T(x) := x - AF(x)$ maps $X$ into $X$ (for the operator $A$ of Section 4 built from an approximate inverse of the Jacobian of a Galerkin truncation of $F$ and the diagonal tail $(-i\bar{\omega}k)^{-1}$, this is Proposition 4). Let $Y_0, \dots, Y_3 \ge 0$ and $Z_0(r), \dots, Z_3(r) \ge 0$ be bounds with $|[T(\bar{x}) - \bar{x}]_0| \le Y_0$, $\|[T(\bar{x}) - \bar{x}]_j\|_\nu \le Y_j$ for $j = 1, 2, 3$, and

$$
\sup_{b, c \in B(r)} \bigl|[DT(\bar{x} + b)c]_0\bigr| \le Z_0(r), \qquad \sup_{b, c \in B(r)} \bigl\|[DT(\bar{x} + b)c]_j\bigr\|_\nu \le Z_j(r) \quad (j = 1, 2, 3),
$$

where $B(r)$ is the closed ball of radius $r$ about $0$ in $X$, and let $p_j(r) := Z_j(r) - r + Y_j$ ($j = 0, \dots, 3$). If $r > 0$ satisfies $p_j(r) < 0$ for $j = 0, 1, 2, 3$, then $F$ has exactly one zero $\tilde{x} = (\tilde{\omega}, \tilde{a}_1, \tilde{a}_2, \tilde{a}_3)$ with $\|\tilde{x} - \bar{x}\|_X \le r$; in particular $|\tilde{\omega} - \bar{\omega}| \le r$ and

$$
\sup_{t \in \mathbb{R}} \Bigl|\sum_{k \in \mathbb{Z}} (\tilde{a}_j)_k e^{i\tilde{\omega} k t} - \sum_{k \in \mathbb{Z}} (\bar{a}_j)_k e^{i\tilde{\omega} k t}\Bigr| \le \|\tilde{a}_j - \bar{a}_j\|_\nu \le r \qquad (j = 1, 2, 3).
$$

If moreover $\tilde{\omega} \ne 0$ (for instance when $|\bar{\omega}| > r$), the functions $\tilde{u}_j(t) := \sum_{k \in \mathbb{Z}} (\tilde{a}_j)_k e^{i\tilde{\omega} k t}$ are real-valued and form a periodic solution, of period $2\pi/|\tilde{\omega}|$, of the Lorenz system, so $r$ bounds the distance in phase space between this periodic orbit and the curve traced by the finite Fourier series of $\bar{x}$ at the same frequency.

The set of admissible radii and its interpretation (smallest radius as error bound, largest as isolation bound) are described on the [radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md).

The source applies this at $\sigma = 10$, $\beta = 8/3$ and three values of $\rho$, with radii polynomials whose coefficients depend continuously on $\nu$; a successful proof at $\nu = 1$ therefore persists to some $\nu > 1$ (Proposition 3), which shows that the orbit extends analytically to a strip around the real axis.

## Depends on

- [Newton-like fixed-point operator and radii polynomials](../radii-polynomial-and-pde-cap/newton-like-operator-and-radii-polynomial.md)
- [Fourier coefficient on the additive circle](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/coefficient.md)

## Proof depends on

- [Radii polynomial fixed-point enclosure theorem](../radii-polynomial-and-pde-cap/radii-polynomial-fixed-point-enclosure-theorem.md)

## Sources

- A. Hungria, J.-P. Lessard, and J. D. Mireles James, *Rigorous numerics for analytic solutions of differential equations: the radii polynomial approach*, Math. Comp. 85(299) (2016), 1427–1459, Section 1, (1.1)–(1.3) and Application 1; Section 2, (2.4); Section 3, (3.3)–(3.11), Propositions 1, 2 and 3 and Remark 4 (the conjugate-symmetric sequence space); and Section 4, (4.1)–(4.2), Proposition 4, (4.18)–(4.19) and Section 4.2, [DOI:10.1090/mcom/3046](https://doi.org/10.1090/mcom/3046). Numbering follows the authors' version of the article.
