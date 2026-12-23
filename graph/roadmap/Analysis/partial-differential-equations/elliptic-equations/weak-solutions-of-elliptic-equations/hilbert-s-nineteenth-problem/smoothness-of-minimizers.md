# Smoothness of minimizers of uniformly convex integrals

Let $\Omega \subseteq \mathbb{R}^n$ be a bounded open set and let $L \colon \mathbb{R}^n \to \mathbb{R}$ be smooth and uniformly convex: there are constants $0 < \lambda \le \Lambda$ with

$$\lambda\, |\xi|^2 \le \xi \cdot D^2 L(p)\, \xi \le \Lambda\, |\xi|^2 \qquad \text{for all } p, \xi \in \mathbb{R}^n .$$

Let $u \in H^1(\Omega)$ be a local minimizer of $E(w) = \int_\Omega L(\nabla w)\, dx$, that is,

$$E(u) \le E(u + \varphi) \qquad \text{for all } \varphi \in C^\infty_c(\Omega).$$

Then $u$ is of class $C^\infty$ in $\Omega$.

The first and main step is that $u$ is of class $C^{1,\alpha}$ in the interior of $\Omega$ for some $\alpha > 0$; it follows from the De Giorgi–Nash theorem applied to the difference quotients of $u$, which are weak solutions of linear uniformly elliptic equations in divergence form with bounded measurable coefficients. The Schauder estimates then give all higher derivatives.

This form of the answer to Hilbert's nineteenth problem asks less of $u$ than the [analytic form](analyticity-of-minimizers.md), a function of $H^1$ in place of a Lipschitz function, and more of the integrand, which is uniformly convex on all of $\mathbb{R}^n$.

## Depends on

- [Sobolev space $H^1(U)$](../mem-h1-on.md)

## Proof depends on

- [De Giorgi–Nash–Moser interior Hölder regularity](../elliptic-fredholm-regularity-and-maximum-principles/de-giorgi-nash-moser-holder-regularity.md)

## Expansion

This page is still to be broken down. A good expansion has a statement page for the weak Euler–Lagrange equation of a local minimizer, a statement page for the equation satisfied by the difference quotients, and a statement page for the step from $C^{1,\alpha}$ to $C^\infty$ by the Schauder estimates.

## Sources

- X. Fernández-Real and X. Ros-Oton, *Regularity Theory for Elliptic PDE*, Zurich Lectures in Advanced Mathematics 28, EMS Press, 2022: Section 3.1 for the notion of local minimizer and the condition (3.1) of uniform convexity, Theorem 3.2 for the $C^{1,\alpha}$ regularity, and the theorem of Section 3.4 with its proof for the statement (numbering read in arXiv:2301.01564v1).
- E. De Giorgi, *Sulla differenziabilità e l'analiticità delle estremali degli integrali multipli regolari*, Mem. Accad. Sci. Torino. Cl. Sci. Fis. Mat. Nat. (3) 3 (1957), 25–43.
- J. Nash, *Continuity of solutions of parabolic and elliptic equations*, Amer. J. Math. 80 (1958), 931–954. These two papers prove the Hölder estimate on which the first step rests.
