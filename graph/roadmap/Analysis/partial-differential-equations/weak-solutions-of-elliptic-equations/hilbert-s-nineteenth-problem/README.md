# Hilbert's nineteenth problem: analyticity of solutions of regular variational problems

Let $F \colon \mathbb{R}^n \to \mathbb{R}$ be real analytic and convex with positive definite second derivative. Every Lipschitz function that minimizes $\int F(\nabla w)\, dx$ on a ball among the Lipschitz functions with the same boundary values is real analytic in the interior of the ball, whatever its boundary values are.

Hilbert asked: "does every lagrangian partial differential equation of a regular variation problem have the property of admitting analytic integrals exclusively?", also when the boundary values are continuous and not analytic (Problem 19, pp. 468–470). He calls a variational problem $\iint F(p, q, z; x, y)\, dx\, dy = \text{minimum}$, with $p = \partial z / \partial x$ and $q = \partial z / \partial y$, regular when $F$ is analytic and $F_{pp} F_{qq} - F_{pq}^2 > 0$. The statement above is the standard modern reading: an integrand that depends on the gradient only, in any number of variables, and Lipschitz solutions, with no further smoothness assumed. In this reading the answer is yes.

## Idea

Harmonic functions are real analytic inside their domain, even when their boundary values are only continuous. The same is true of the functions whose graphs are minimal surfaces. Both are solutions of variational problems, of the Dirichlet integral $\int |\nabla w|^2$ and of the area $\int \sqrt{1 + |\nabla w|^2}$, and Hilbert asked whether this is the reason.

A minimizer satisfies the Euler–Lagrange equation $\sum F_{ij}(\nabla u)\, u_{ij} = 0$, which is elliptic because $F$ is convex. For a linear elliptic equation with analytic coefficients and an analytic right-hand side, every solution is analytic; this is [analytic elliptic regularity](../../analytic-elliptic-regularity.md). The Euler–Lagrange equation is not linear. Classical methods show that a solution with Hölder continuous first derivatives is smooth, and analytic when $F$ is: once the coefficients $F_{ij}(\nabla u)$ are known to be Hölder continuous, the equation is close to the Laplace equation at small scales, and each gain of regularity for $u$ improves the coefficients. The difficulty is the start. The minimizer that the direct method of the calculus of variations produces is only known to have bounded first derivatives, or square integrable ones in the setting where the second derivative of $F$ is bounded above and below by positive constants on all of $\mathbb{R}^n$. In both settings the coefficients $F_{ij}(\nabla u)$ are bounded measurable functions that satisfy an ellipticity condition, and nothing more is known about them. De Giorgi and Nash closed this gap in the late 1950s. They showed that solutions of linear elliptic equations in divergence form are Hölder continuous with no assumption of continuity on the coefficients, and the derivatives of a minimizer solve such equations. For systems of equations, where the unknown has several components, minimizers can have singularities.

## Statements

- [Analyticity of minimizers of regular variational integrals](analyticity-of-minimizers.md)
- [Smoothness of minimizers of uniformly convex integrals](smoothness-of-minimizers.md): the form of the answer for minimizers in the Sobolev space $H^1$ and smooth integrands
- [De Giorgi–Nash theorem](de-giorgi-nash-theorem.md): Hölder continuity of weak solutions of linear equations with bounded measurable coefficients, the step on which both rest

## In Mathlib

- [Analytic functions on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Basic.lean#L119 "AnalyticOnNhd")
- [Hölder continuity on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Holder.lean#L56 "HolderOnWith")
- [Harmonic functions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean#L48 "InnerProductSpace.HarmonicOnNhd")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 19, pp. 468–470. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli regolari*, Mem. Accad. Sci. Torino. Cl. Sci. Fis. Mat. Nat. (3) 3 (1957), 25–43.
- J. Nash, *Continuity of solutions of parabolic and elliptic equations*, Amer. J. Math. 80 (1958), 931–954.
- E. De Giorgi, *Un esempio di estremali discontinue per un problema variazionale di tipo ellittico*, Boll. Un. Mat. Ital. (4) 1 (1968), 135–137, and C. Mooney and O. Savin, *Some singular minimizers in low dimensions in the calculus of variations*, Arch. Ration. Mech. Anal. 221 (2016), 1–22, for systems: the first shows that the theorem of De Giorgi and Nash fails for them, and the introduction of the second gives the history of the singular minimizers (read in arXiv:1503.00671v1).
- C. Mooney, *Hilbert's 19th problem revisited*, Boll. Unione Mat. Ital. 15 (2022), 483–501 (read in arXiv:2106.02507v2).
- X. Fernández-Real and X. Ros-Oton, *Regularity Theory for Elliptic PDE*, Zurich Lectures in Advanced Mathematics 28, EMS Press, 2022, Chapter 3 (read in arXiv:2301.01564v1).
- J. Serrin, *The solvability of boundary value problems (Hilbert's problem 19)*, pp. 507–524, and E. Bombieri, *Variational problems and elliptic equations (Hilbert's problem 20)*, pp. 525–535, in *Mathematical Developments Arising from Hilbert Problems*, Proc. Sympos. Pure Math. 28, Amer. Math. Soc., 1976; the volume's surveys of problems 19 and 20, with the titles and problem numbers as its record gives them.
