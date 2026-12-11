# Analyticity of minimizers of regular variational integrals

Let $n \ge 1$, let $B_1 \subseteq \mathbb{R}^n$ be the open unit ball, and let $F \colon \mathbb{R}^n \to \mathbb{R}$ be a real analytic convex function with $\det D^2 F(p) > 0$ for every $p$. For a Lipschitz function $w$ on $B_1$ put

$$J(w) = \int_{B_1} F(\nabla w)\, dx .$$

Let $u$ be a Lipschitz function on $B_1$ that minimizes $J$ among the Lipschitz functions with the same boundary values. Then $u$ is real analytic in $B_1$.

The hypothesis on $u$ is equivalent to the statement that $u$ is a Lipschitz solution, in the sense of distributions, of the Euler–Lagrange equation of $J$,

$$\operatorname{div}\bigl(\nabla F(\nabla u)\bigr) = \sum_{i,j} F_{ij}(\nabla u)\, u_{ij} = 0, \qquad \text{that is,} \qquad \int_{B_1} \nabla F(\nabla u) \cdot \nabla \psi \, dx = 0 \ \text{ for all } \psi \in C^1_0(B_1).$$

No regularity of the boundary values is assumed: the theorem holds in the interior even if the boundary values are not analytic. The analyticity of $F$ cannot be dropped: for $n \ge 2$ there are smooth, uniformly convex $F$ for which the equation has solutions that are not analytic.

**Proof.** Each partial derivative $v = \partial_k u$ satisfies the linear equation $\sum_{i,j} \partial_i \bigl( F_{ij}(\nabla u)\, \partial_j v \bigr) = 0$, whose coefficients are bounded and uniformly elliptic on $B_1$, since $\nabla u$ is bounded, and are not known to be continuous. The De Giorgi–Nash theorem gives a Hölder estimate for $v$, so $\nabla u$ is Hölder continuous in the interior. Then the coefficients are Hölder continuous, and the Schauder estimates, applied repeatedly, show that $u$ is smooth. For analytic $F$, bounds of the form $\|D^k u\|_{L^\infty} \le C^k k!$ on the derivatives of $u$ in a smaller ball, or an extension to a complex domain, show that $u$ is analytic.

Bernstein proved in 1904 that solutions of class $C^3$ are analytic when $n = 2$. By the early 1930s it was known, in every dimension, that solutions of class $C^{1,\alpha}$ are analytic. The step from Lipschitz solutions to solutions of class $C^{1,\alpha}$ is due to Morrey for $n = 2$ and to De Giorgi and to Nash for all $n$.

## Proof depends on

- [De Giorgi–Nash–Moser interior Hölder regularity](../elliptic-fredholm-regularity-and-maximum-principles/de-giorgi-nash-moser-holder-regularity.md)

## Expansion

This page is still to be broken down. A good expansion has a definition page for Lipschitz minimizers of the integral and a statement page for their equivalence with weak solutions of the Euler–Lagrange equation, a statement page for the interior Schauder estimates for equations in divergence form with Hölder continuous coefficients, a statement page for the step from $C^{1,\alpha}$ to smoothness, and a statement page for the analyticity of smooth solutions of analytic elliptic equations of this form.

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 19, pp. 468–470. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- C. Mooney, *Hilbert's 19th problem revisited*, Boll. Unione Mat. Ital. 15 (2022), 483–501: Section 2, with Remarks 2.1 and 2.2 and Exercises 1 and 3 of Section 2.1, for the statement, the equivalence, the outline of the proof, the history and the role of analyticity (read in arXiv:2106.02507v2).
- S. Bernstein, *Sur la nature analytique des solutions des équations aux dérivées partielles du second ordre*, Math. Ann. 59 (1904), 20–76.
- C. B. Morrey, *On the solutions of quasi-linear elliptic partial differential equations*, Trans. Amer. Math. Soc. 43 (1938), 126–166, for $n = 2$.
- E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli regolari*, Mem. Accad. Sci. Torino. Cl. Sci. Fis. Mat. Nat. (3) 3 (1957), 25–43.
- J. Nash, *Continuity of solutions of parabolic and elliptic equations*, Amer. J. Math. 80 (1958), 931–954.
