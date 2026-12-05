# Solvability of the Anitescu–Potra velocity-impulse LCP

For any positive-definite mass matrix $M \succ 0$ and nonnegative friction coefficients $\mu_i \ge 0$, the Anitescu–Potra velocity-impulse LCP matrix $A_{\mathrm{AP}}$ is copositive and satisfies $z^\top q_{\mathrm{AP}} = 0$ on every solution of the homogeneous LCP, guaranteeing a solution via Lemke's algorithm for every $v_{\mathrm{free}}$ and avoiding Painlevé non-existence.

Consider the Anitescu–Potra velocity-impulse LCP $0 \le z \perp A_{\mathrm{AP}} z + q_{\mathrm{AP}} \ge 0$ with $M \succ 0$, $\mu_i \ge 0$ ($U = \operatorname{diag}(\mu_1, \dots, \mu_m) \succeq 0$), and $v_{\mathrm{free}} \in \mathbb{R}^n$. Then:

1. **Copositivity of $A_{\mathrm{AP}}$.** For every $z = (c_n, \beta, \lambda) \ge 0$,

    $$
    z^\top A_{\mathrm{AP}} z = \big\|M^{-1/2}(N c_n + D\beta)\big\|_2^2 + \lambda^\top U c_n \ge 0,
    $$

    so $A_{\mathrm{AP}}$ is a **copositive** matrix (note that $A_{\mathrm{AP}}$ is generally *not* copositive-plus when $\mu_i > 0$: e.g., $z = (0, 0, \lambda)$ with $\lambda > 0$ satisfies $z^\top A_{\mathrm{AP}} z = 0$ while $(A_{\mathrm{AP}} + A_{\mathrm{AP}}^\top)z = (U\lambda, 0, 0) \ne 0$).

2. **Zero-ray orthogonality.** Every solution $z = (c_n, \beta, \lambda) \ge 0$ of the homogeneous LCP ($A_{\mathrm{AP}} z \ge 0$, $z^\top A_{\mathrm{AP}} z = 0$) satisfies $N c_n + D\beta = 0$, and therefore

    $$
    z^\top q_{\mathrm{AP}} = (N c_n + D\beta)^\top v_{\mathrm{free}} = 0 \ge 0.
    $$

3. **Unconditional solvability.** For every $v_{\mathrm{free}} \in \mathbb{R}^n$ and arbitrarily large friction coefficients $\mu_i \ge 0$, the velocity-impulse LCP has at least one solution $z = (c_n, \beta, \lambda) \ge 0$, and Lemke's complementary pivoting algorithm terminates at a solution in finitely many pivots (under standard non-degeneracy / lexicographic tie-breaking).

## Expansion

A modular breakdown into self-contained concept pages requires:

1. **Copositivity lemma for $A_{\mathrm{AP}}$.** Establish the quadratic identity for $z^\top A_{\mathrm{AP}} z \ge 0$ for all $z \ge 0$ using cancellation of $\beta^\top E \lambda - \lambda^\top E^\top \beta = 0$.
2. **Homogeneous LCP ray orthogonality.** Show that if $z = (c_n, \beta, \lambda) \ge 0$ satisfies $A_{\mathrm{AP}} z \ge 0$ and $z^\top A_{\mathrm{AP}} z = 0$, then $\|M^{-1/2}(N c_n + D\beta)\|_2^2 = 0$ and $\lambda^\top U c_n = 0$, forcing $N c_n + D\beta = 0$ and hence $z^\top q_{\mathrm{AP}} = (N c_n + D\beta)^\top v_{\mathrm{free}} = 0$.
3. **Lemke solvability for copositive LCPs with ray condition.** Prove that Lemke's algorithm cannot terminate on a secondary ray for any copositive matrix $A$ satisfying the implication ($z \in \mathrm{SOL}(0, A) \implies z^\top q \ge 0$) — Anitescu–Potra (1997) and Cottle–Pang–Stone (2009) — and apply it to $(A_{\mathrm{AP}}, q_{\mathrm{AP}})$.

## Depends on

- [Polyhedral Coulomb friction cone and Stewart–Trinkle LCP](polyhedral-coulomb-friction-cone-and-stewart-trinkle-lcp.md)

## Proof depends on

- [Polyhedral Coulomb friction cone and Stewart–Trinkle LCP](polyhedral-coulomb-friction-cone-and-stewart-trinkle-lcp.md)

## Background

- [Painlevé paradox of frictional rigid-body acceleration](painleve-paradox-of-frictional-rigid-body-acceleration.md): explains why velocity-impulse formulations succeed where acceleration-level frictional LCPs can fail.

## Sources

- M. Anitescu and F. A. Potra, *Formulating Dynamic Multi-Rigid-Body Contact Problems with Friction as Solvable Linear Complementarity Problems*, Nonlinear Dynamics 14(3) (1997), 231–247, [doi:10.1023/A:1008292328909](https://doi.org/10.1023/A:1008292328909), copositivity and Lemke solvability of the velocity-impulse LCP.
- R. W. Cottle, J.-S. Pang, and R. E. Stone, *The Linear Complementarity Problem*, Classics in Applied Mathematics 60, SIAM, 2009, [doi:10.1137/1.9780898719000](https://doi.org/10.1137/1.9780898719000), Lemke's algorithm and copositive linear complementarity problems.
- D. E. Stewart, *Dynamics with Inequalities: Impacts and Hard Constraints*, SIAM, 2011, [doi:10.1137/1.9781611970715](https://doi.org/10.1137/1.9781611970715), existence of solutions and continuum convergence for velocity-impulse time-stepping.
