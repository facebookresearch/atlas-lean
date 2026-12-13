# Aronson–Weinberger hair-trigger effect and spreading speed theorem

This node covers the theorems of D. G. Aronson and H. F. Weinberger (1975, 1978) on multidimensional nonlinear diffusion $\partial_t u = \Delta u + f(u)$ on $\mathbb{R}^d$ for population-genetic and ecological nonlinearities $f \in C^1([0, 1])$ with $f(0) = f(1) = 0$. Such an $f$ is *monostable* (heterozygote-intermediate) if $f > 0$ on $(0, 1)$, and *bistable* (Allee / heterozygote-inferior) if $f < 0$ on $(0, \alpha)$ and $f > 0$ on $(\alpha, 1)$ for some $\alpha \in (0, 1)$. Write $c^*$ for the minimal speed of one-dimensional traveling fronts $u(t, x) = U(x - c t)$ joining $U(-\infty) = 1$ to $U(+\infty) = 0$; it is positive in the monostable case and in the bistable case with $\int_0^1 f > 0$.

1. *Asymptotic speed of propagation*: Let $0 \le u_0 \le 1$ be a nontrivial compactly supported initial datum, and suppose either that $f$ is monostable and satisfies the hair-trigger condition $\liminf_{u \to 0^+} u^{-(1 + 2/d)} f(u) > 0$ (equivalently, $f(u) \ge \kappa u^{1 + 2/d}$ on $(0, \delta)$ for some $\kappa, \delta > 0$), or that $f$ is bistable with $\int_0^1 f > 0$ and, for some $\eta > 0$ with $\alpha + \eta < 1$, $u_0 \ge \alpha + \eta$ on a ball of a sufficiently large radius $R(\eta)$. Then $\lim_{t\to\infty} \sup_{|x| \ge c t} u(t, x) = 0$ for every $c > c^*$ and $\lim_{t\to\infty} \inf_{|x| \le c t} u(t, x) = 1$ for every $0 \le c < c^*$.
2. *Hair-trigger effect*: If $f$ is monostable and satisfies the hair-trigger condition of item 1 (in particular whenever $f'(0) > 0$), then *every* nontrivial initial datum $0 \le u_0 \le 1$, $u_0 \not\equiv 0$, however small or localized, invades: $u(t, \cdot)$ converges locally uniformly to $1$ as $t \to \infty$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Comparison principle and radially symmetric compactly supported subsolutions on $\mathbb{R}^d$ for $\partial_t u = \Delta u + f(u)$.
2. Proof of the hair-trigger effect under $\liminf_{u\to 0^+} u^{-(1+2/d)} f(u) > 0$ (and counterexample showing extinction of small perturbations when $f(u) \sim u^p$ with $p > 1 + 2/d$, the Fujita exponent).
3. Proof of the exact asymptotic spreading speed $c^*$ coinciding with the minimal 1D traveling-front speed.

## Sources

- D. G. Aronson and H. F. Weinberger, "Multidimensional nonlinear diffusion arising in population genetics", *Advances in Mathematics* 30 (1978), 33–76.
- D. G. Aronson and H. F. Weinberger, "Nonlinear diffusion in population genetics, combustion, and nerve pulse propagation", in *Partial Differential Equations and Related Topics*, Lecture Notes in Mathematics, Vol. 446, Springer, Berlin, 1975, 5–49.
