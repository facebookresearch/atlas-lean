# Kato Distributional Inequality

If $u$ and $\Delta u$ are locally integrable, then $\Delta|u|\ge\operatorname{Re}\big(\overline{\operatorname{sgn}u}\,\Delta u\big)$ as distributions; as a consequence, Schrodinger operators with nonnegative locally square-integrable potentials are essentially self-adjoint on smooth compactly supported functions.

Let $n\ge 1$. For a measurable $u:\mathbb{R}^n\to\mathbb{C}$ put $\operatorname{sgn}u(x)=u(x)/|u(x)|$ if $u(x)\ne 0$ and $\operatorname{sgn}u(x)=0$ otherwise. Inequalities between distributions mean $T\ge S$ iff $T(\varphi)\ge S(\varphi)$ for every real $\varphi\in C_c^\infty(\mathbb{R}^n)$ with $\varphi\ge 0$.

**Theorem (Kato's inequality).** Let $u\in L^1_{\mathrm{loc}}(\mathbb{R}^n)$ with distributional Laplacian $\Delta u\in L^1_{\mathrm{loc}}(\mathbb{R}^n)$. Then, in the sense of distributions,

$$
\Delta|u|\ge\operatorname{Re}\big(\overline{\operatorname{sgn}u}\;\Delta u\big).
$$

**Corollary (Kato).** Let $V\in L^2_{\mathrm{loc}}(\mathbb{R}^n)$ be real-valued with $V\ge 0$ almost everywhere. Then $-\Delta+V$ is essentially self-adjoint on $C_c^\infty(\mathbb{R}^n)$.

## Context

Kato's inequality controls the absolute value of a wave function by its Laplacian without any smoothness, and it is the standard route to self-adjointness of molecular Hamiltonians with singular potentials. An analogous inequality for magnetic Laplacians with regular vector potentials underlies the diamagnetic comparison of semigroups.

## Depends on

None.

## Proof depends on

None.

## Expansion

For smooth $u$ one regularizes $u_\varepsilon=\sqrt{|u|^2+\varepsilon^2}$ and computes $u_\varepsilon\Delta u_\varepsilon+|\nabla u_\varepsilon|^2=\operatorname{Re}(\bar u\Delta u)+|\nabla u|^2$; since $|\nabla u_\varepsilon|\le|\nabla u|$ this gives $\Delta u_\varepsilon\ge\operatorname{Re}(\bar u\Delta u)/u_\varepsilon$, and letting $\varepsilon\to 0$ yields the inequality. For general $u$ one mollifies, notes $u*j_\delta\to u$ and $\Delta u*j_\delta\to\Delta u$ in $L^1_{\mathrm{loc}}$, and passes to the limit along an almost everywhere convergent subsequence using dominated convergence. For the corollary, essential self-adjointness reduces to showing that $u\in L^2$ with $(-\Delta+V+1)u=0$ in distributions forces $u=0$; Kato's inequality gives $\Delta|u|\ge(V+1)|u|\ge|u|$, and positivity of $(-\Delta+1)^{-1}$ forces $|u|=0$. Prerequisites are mollification estimates in $L^1_{\mathrm{loc}}$, positivity preservation of $(-\Delta+1)^{-1}$ on tempered distributions, and the deficiency-index criterion for essential self-adjointness of nonnegative operators.

## Sources

- [T. Kato, Schrodinger operators with singular potentials, Israel J. Math. 13 (1972) 135-148](https://doi.org/10.1007/BF02760233)
