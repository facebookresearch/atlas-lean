# Auffinger–Ben Arous–Černý annealed complexity of spherical p-spin glasses

The logarithmic asymptotics of expected critical points of the pure spherical $p$-spin Hamiltonian yield closed-form annealed complexity functions $\Theta_p(u)$ and $\Theta_{k,p}(u)$ with threshold energy $-E_\infty(p) = -2\sqrt{(p-1)/p}$ and layered low-index bands.

Let $p \ge 2$ be an integer, and define the *threshold energy*

$$
E_\infty(p) := 2 \sqrt{\frac{p - 1}{p}}.
$$

For $u \le -E_\infty(p)$, define the rescaled GOE edge large-deviation rate function

$$
I_1(u) := \frac{2}{E_\infty(p)^2} \int_{u}^{-E_\infty(p)} \sqrt{z^2 - E_\infty(p)^2}\, dz
= -\frac{u}{E_\infty(p)^2} \sqrt{u^2 - E_\infty(p)^2} - \log\Bigl(-u + \sqrt{u^2 - E_\infty(p)^2}\Bigr) + \log E_\infty(p) \ge 0.
$$

Define the *total annealed complexity* $\Theta_p : \mathbb{R} \to \mathbb{R}$ and the *index-$k$ annealed complexity* $\Theta_{k, p} : \mathbb{R} \to \mathbb{R}$ (for fixed integer $k \ge 0$) by

$$
\Theta_p(u) := \begin{cases}
\dfrac{1}{2}\log(p - 1) - \dfrac{p - 2}{4(p - 1)}\, u^2 - I_1(u), & u \le -E_\infty(p), \\[8pt]
\dfrac{1}{2}\log(p - 1) - \dfrac{p - 2}{4(p - 1)}\, u^2, & -E_\infty(p) \le u \le 0, \\[8pt]
\dfrac{1}{2}\log(p - 1), & u \ge 0,
\end{cases}
$$

$$
\Theta_{k, p}(u) := \begin{cases}
\dfrac{1}{2}\log(p - 1) - \dfrac{p - 2}{4(p - 1)}\, u^2 - (k + 1)\, I_1(u), & u \le -E_\infty(p), \\[8pt]
\dfrac{1}{2}\log(p - 1) - \dfrac{p - 2}{p}, & u \ge -E_\infty(p).
\end{cases}
$$

**Theorem (Auffinger–Ben Arous–Černý, 2013, Theorems 2.5, 2.8, 2.14, and 2.15).** For every integer $p \ge 2$, every fixed integer $k \ge 0$, and every $u \in \mathbb{R}$:

1. (Asymptotic total and index-$k$ annealed complexity.)

$$
\lim_{N \to \infty} \frac{1}{N} \log \mathbb{E}\bigl[\operatorname{Crt}_N(u)\bigr] = \Theta_p(u),
\qquad
\lim_{N \to \infty} \frac{1}{N} \log \mathbb{E}\bigl[\operatorname{Crt}_{N, k}(u)\bigr] = \Theta_{k, p}(u).
$$

2. (Layered low-energy critical structure for $p \ge 3$.) For every $p \ge 3$, $\Theta_{k, p}(-E_\infty(p)) = \frac{1}{2}\log(p - 1) - \frac{p - 2}{p} > 0$, so each $\Theta_{k, p}$ has a unique zero $-E_k(p) < -E_\infty(p)$ satisfying the strict hierarchy

$$
-E_0(p) < -E_1(p) < -E_2(p) < \dots < -E_\infty(p),
\qquad
\lim_{k \to \infty} E_k(p) = E_\infty(p).
$$

3. (Exponential absence above $-E_\infty$ and below $-E_k$.) For every $k \ge 0$ and $\varepsilon > 0$, critical points of finite index $k$ above $-N(E_\infty(p) - \varepsilon)$ occur with super-exponentially small probability ($\limsup N^{-2} \log \mathbb{P} < 0$, Theorem 2.14), and critical points of index at least $k$ below $-N(E_k(p) + \varepsilon)$ occur with exponentially small probability ($\limsup N^{-1} \log \mathbb{P} < 0$, Theorem 2.15).

## Depends on

- [Auffinger–Ben Arous–Černý exact finite-N complexity identities](auffinger-ben-arous-cerny-exact-finite-n-formula.md): exact finite-$N$ identities for $\mathbb{E}[\mathrm{Crt}_{N,k}(B)]$ and $\mathbb{E}[\mathrm{Crt}_N(B)]$
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): GOE $k$-th eigenvalue large deviation rate function $(k+1) J_1$

## Proof depends on

- [Auffinger–Ben Arous–Černý exact finite-N complexity identities](auffinger-ben-arous-cerny-exact-finite-n-formula.md): Varadhan's lemma applied to the finite-$N$ $\mathrm{GOE}^N$ expectation
- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): change of variables $z = -x E_\infty / \sqrt{2}$ matching $J_1$ to $I_1$ and semicircle convergence inside $[-\sqrt{2}, \sqrt{2}]$

## Sources

- A. Auffinger, G. Ben Arous, and J. Černý, "Random Matrices and Complexity of Spin Glasses", *Communications on Pure and Applied Mathematics* 66 (2013), 165–201, Theorems 2.5, 2.8, 2.14, and 2.15, [doi:10.1002/cpa.21422](https://doi.org/10.1002/cpa.21422).
