# Nonlocal-to-local singular limit: failure for even kernels and convergence for exponential and convex look-ahead kernels

As the kernel scale $\varepsilon \to 0^+$, solutions of a one-dimensional nonlocal conservation law need not converge to the entropy solution of the local law for even kernels, while for the exponential look-ahead kernel, and for convex look-ahead kernels, they converge to it.

Throughout, $\eta_\varepsilon(x) = \varepsilon^{-1} \eta(x/\varepsilon)$ for $\varepsilon > 0$, and $u * \eta_\varepsilon$ is the convolution in the space variable, as on the page defining the nonlocal conservation law.

1. (**Even kernels: no convergence.**) Let $\eta \in C_c^\infty(\mathbb{R})$ be even, with $\eta \ge 0$, $\eta(x) = 0$ for $|x| \ge 1$ and $\int \eta = 1$, and let $\bar{u} = \mathbf{1}_{(-1, 0)}$. Let $u_\varepsilon$ be the solution, unique among locally bounded distributional solutions, of $\partial_t u_\varepsilon + \partial_x\bigl(u_\varepsilon\, (u_\varepsilon * \eta_\varepsilon)\bigr) = 0$, $u_\varepsilon(0, \cdot) = \bar{u}$, and let $u$ be the entropy admissible solution of the Burgers equation $\partial_t u + \partial_x(u^2) = 0$, $u(0, \cdot) = \bar{u}$. Then for every $\delta > 0$ and every $t > 0$ there is no sequence $\varepsilon_k \to 0^+$ with $u_{\varepsilon_k}(t, \cdot) \to u(t, \cdot)$ strongly in $L^{1 + \delta}(\mathbb{R})$ (Colombo–Crippa–Spinolo 2019, Counterexample 5.5).
2. (**Exponential look-ahead kernel: convergence.**) Let $T > 0$, let $q_0 \in L^\infty(\mathbb{R}; [0, \infty))$ have bounded total variation, and let $V \in W^{1,\infty}_{\mathrm{loc}}(\mathbb{R})$ with $V'(s) \le 0$ for $s \in [\operatorname{ess\,inf} q_0, \|q_0\|_{L^\infty}]$. For $\varepsilon > 0$ let $q_\varepsilon \in C([0, T]; L^1_{\mathrm{loc}}(\mathbb{R}))$ be the unique weak solution of

    $$
    \partial_t q_\varepsilon + \partial_x\bigl(V(W_\varepsilon[q_\varepsilon])\, q_\varepsilon\bigr) = 0, \qquad q_\varepsilon(0, \cdot) = q_0, \qquad W_\varepsilon[q]\,(t, x) = \frac{1}{\varepsilon} \int_x^\infty e^{(x - y)/\varepsilon}\, q(t, y)\, dy.
    $$

    Then, as $\varepsilon \to 0^+$, both $W_\varepsilon[q_\varepsilon]$ and $q_\varepsilon$ converge in $C([0, T]; L^1_{\mathrm{loc}}(\mathbb{R}))$ to the entropy solution of $\partial_t q + \partial_x(V(q)\, q) = 0$, $q(0, \cdot) = q_0$ (Coclite–Coron–De Nitti–Keimer–Pflug 2023, Theorems 2.1 and 4.2).
3. (**Convex look-ahead kernels: convergence.**) Let $u_0 \in L^\infty(\mathbb{R})$ with $0 \le u_0 \le 1$ and $\mathrm{TotVar}\, u_0 < \infty$; let $V$ be Lipschitz with $V' \le 0$ on $[0, 1]$; and let $\eta \in (L^1 \cap L^\infty)(\mathbb{R})$ with $\eta \ge 0$, $\operatorname{supp} \eta \subseteq (-\infty, 0]$, $\int \eta = 1$, $\eta$ nondecreasing and convex on $(-\infty, 0]$. Let $u_\varepsilon$ be the unique bounded distributional solution of $\partial_t u_\varepsilon + \partial_x\bigl(V(u_\varepsilon * \eta_\varepsilon)\, u_\varepsilon\bigr) = 0$, $u_\varepsilon(0, \cdot) = u_0$, let $w_\varepsilon = u_\varepsilon * \eta_\varepsilon$, and let $u$ be the entropy admissible solution of $\partial_t u + \partial_x(V(u)\, u) = 0$, $u(0, \cdot) = u_0$. Then $w_\varepsilon \to u$ strongly in $L^1_{\mathrm{loc}}(\mathbb{R}_+ \times \mathbb{R})$ and $u_\varepsilon \to u$ weakly-$*$ in $L^\infty(\mathbb{R}_+ \times \mathbb{R})$ (Colombo–Crippa–Marconi–Spinolo 2023, Theorem 1.3 with (1.11)).

## Remarks

The source's claims beyond the statement above. Colombo, Crippa, Marconi and Spinolo: "Bressan and Shen [4, 5] established convergence in the local limit in the case $\eta(x) = \mathbf{1}_{]-\infty,0]}(x)e^x$ and under the assumption that the initial datum has finite total variation and is bounded away from 0." (Section 1). Bressan and Shen, for the kernel $\varepsilon^{-1} e^{-s/\varepsilon}$ applied to the density ahead: "Let the velocity function $v$ be affine. Consider any uniformly positive initial datum $\bar{\rho} \in BV$. Then as $\varepsilon \to 0$, the corresponding solutions $\rho_\varepsilon$ to (1.1), (5.1), (1.5) converge to the unique entropy admissible solution of (1.7)." (Theorem 6.1).

## Depends on

- [Nonlocal scalar conservation law with convolution-dependent velocity](nonlocal-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)

## Proof depends on

- [Nonlocal scalar conservation law with convolution-dependent velocity](nonlocal-scalar-conservation-law.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](../scalar-conservation-laws-and-entropy-solutions/kruzkov-entropy-solution.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](../scalar-conservation-laws-and-entropy-solutions/kruzkov-l1-contraction-and-uniqueness.md)

## Sources

- [M. Colombo, G. Crippa, and L. V. Spinolo, On the singular local limit for conservation laws with nonlocal fluxes, *Arch. Ration. Mech. Anal.* 233 (2019), 1131–1167](https://doi.org/10.1007/s00205-019-01375-8), Section 2.2, Proposition 2.3, and Section 5: eqs. (5.1), (5.2) and (5.22), Counterexample 5.5 (numbering of arXiv:1710.04547v2).
- [G. M. Coclite, J.-M. Coron, N. De Nitti, A. Keimer, and L. Pflug, A general result on the approximation of local conservation laws by nonlocal conservation laws: the singular limit problem for exponential kernels, *Ann. Inst. H. Poincaré C Anal. Non Linéaire* 40 (2023), 1205–1223](https://doi.org/10.4171/AIHPC/58), Section 2: Definition 2.1, Assumption 2.1 and Theorem 2.1; Section 4, Theorem 4.2 (numbering of arXiv:2012.13203v1).
- [M. Colombo, G. Crippa, E. Marconi, and L. V. Spinolo, Nonlocal traffic models with general kernels: singular limit, entropy admissibility, and convergence rate, *Arch. Ration. Mech. Anal.* 247 (2023), Article 18](https://doi.org/10.1007/s00205-023-01845-0), Section 1: eqs. (1.1)–(1.8) and (1.11), Theorem 1.3; Section 2, Proposition 2.1 (numbering of arXiv:2206.03949v1).
- [A. Bressan and W. Shen, On traffic flow with nonlocal flux: a relaxation representation, *Arch. Ration. Mech. Anal.* 237 (2020), 1213–1236](https://doi.org/10.1007/s00205-020-01529-z), Section 1, assumptions (A1)–(A2), and Theorem 6.1 (numbering of arXiv:1911.03636v2).
