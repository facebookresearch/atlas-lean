# Linearized RG operator, scaling dimensions, and Widom scaling

Linearizing a differentiable RG map $\mathcal{R}_b$ at a fixed point $K^*$ yields eigenvalues $b^{y_i}$ separating relevant ($y_i > 0$), marginal ($y_i = 0$), and irrelevant ($y_i < 0$) directions; the standard renormalization-group argument then leads to Widom's scaling law from two relevant eigenvalues.

Let $\mathcal{R}_b : \mathcal{D} \subset \mathcal{K} \to \mathcal{K}$ be a $C^2$ renormalization-group transformation at scale factor $b > 1$ with a fixed point $K^* = \mathcal{R}_b(K^*)$ and analytic background shift $g_b$ near $K^*$. Let $L_b = D\mathcal{R}_b(K^*)$ be the Fréchet derivative at $K^*$. Suppose $L_b$ is diagonalizable (on its spectral decomposition) with positive eigenvalues $\lambda_i = b^{y_i}$ defining the *RG scaling exponents* $y_i = \log_b \lambda_i$:

1. *Relevant* if $y_i > 0$ (grows under coarse-graining);
2. *Marginal* if $y_i = 0$;
3. *Irrelevant* if $y_i < 0$ (contracts toward $K^*$, spanning the critical surface).

## Remarks

*The renormalization-group scaling argument (Wilson–Kogut, 1974).* The following is the standard RG argument and the universality hypothesis, not a theorem in this generality: the singular part $f_s$ and the regularity of $f_{\mathrm{reg}}$ are not defined here. Suppose $K^*$ has exactly two relevant directions with exponents $y_t > 0$ (thermal) and $y_h > 0$ (magnetic), while every remaining spectral direction lies in the strictly contracting stable subspace ($\sup_{i > 2} y_i < 0$). In local nonlinear scaling coordinates $(u_t, u_h, u_{\mathrm{irr}})$ near $K^*$ conjugating $\mathcal{R}_b$ to $(b^{y_t} u_t, b^{y_h} u_h, \mathcal{R}_\perp(u_{\mathrm{irr}}))$:

1. Iterating $f(K) = g_b(K) + b^{-d} f(\mathcal{R}_b(K))$ splits $f = f_{\mathrm{reg}} + f_s$ where the singular part satisfies Widom's generalized homogeneity

$$
f_s(u_t, u_h, u_{\mathrm{irr}}) = b^{-d n}\, f_s\big(b^{n y_t} u_t,\, b^{n y_h} u_h,\, b^{n y_{\mathrm{irr}}} u_{\mathrm{irr}}\big)
$$

for every $n \ge 1$.
2. Provided $f_s$ is continuous at $u_{\mathrm{irr}} = 0$ (no dangerous irrelevant variables), sending $b^n \sim |u_t|^{-1/y_t}$ eliminates $u_{\mathrm{irr}}$ and recovers Widom scaling $f_s(u_t, u_h, 0) = |u_t|^{d/y_t} \Phi_{\pm}(u_h / |u_t|^{y_h/y_t})$ with $\nu = 1 / y_t$ and universal critical exponents shared by every interaction on the same stable manifold (universality class).

## Depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): RG map $\mathcal{R}_b$, fixed point $K^*$, and free-energy shift identity
- [Critical-exponent scaling and hyperscaling identities](../landau-ginzburg-and-critical-scaling/thermodynamic-scaling-and-hyperscaling-identities.md): critical-exponent formulas in terms of $(y_t, y_h, d)$

## Proof depends on

- [Kadanoff block-spin renormalization-group transformation](kadanoff-block-spin-renormalization-map.md): iterated free-energy shift recursion along $\mathcal{R}_b^k K$
- [Critical-exponent scaling and hyperscaling identities](../landau-ginzburg-and-critical-scaling/thermodynamic-scaling-and-hyperscaling-identities.md): extraction of critical exponents from homogeneity

## Sources

- K. G. Wilson and J. Kogut, "The renormalization group and the $\epsilon$ expansion", *Physics Reports* 12 (1974), 75–199, §4, [doi:10.1016/0370-1573(74)90023-4](https://doi.org/10.1016/0370-1573(74)90023-4).
- J. Cardy, *Scaling and Renormalization in Statistical Physics*, Cambridge University Press, 1996, Chapter 3, §§3.2–3.4, [doi:10.1017/CBO9781316036440](https://doi.org/10.1017/CBO9781316036440).
