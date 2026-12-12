# Second-order sufficient conditions for optimal control of a chemotactic phase-field tumour model

Let $\Omega \subset \mathbb R^3$ be a smooth bounded domain, $T > 0$, $Q = \Omega \times (0,T)$, and let the [data of the chemotactic phase-field tumour model](../../../chemotactic-phase-field-tumour-control/model.md) satisfy [its assumptions](../../../chemotactic-phase-field-tumour-control/assumptions.md): (W1)–(W4), (S1)–(S4) and (2.33)–(2.34) of the source, for the viscous Cahn–Hilliard–reaction–diffusion system with chemotaxis whose unknowns are the tumour fraction $\varphi$, the chemical potential $\mu$ and the nutrient $\sigma$, with cytotoxic drug $u_1$ acting through $\mathbb h(\varphi)$ and nutrient supply $u_2$. Let the [cost data](../../../chemotactic-phase-field-tumour-control/cost-data.md) satisfy [their assumptions](../../../chemotactic-phase-field-tumour-control/assumptions-2.md), with no final-time tracking, $b_2 = 0$ (the source's (C4)), so that the [cost](../../../chemotactic-phase-field-tumour-control/cost.md) is

$$
\mathcal J(\varphi, \mathbf u) = \frac{b_1}{2}\int_Q |\varphi - \hat\varphi_Q|^2 + \frac{b_0}{2}\int_Q |\mathbf u|^2 ,
$$

and let the [box of control bounds](../../../chemotactic-phase-field-tumour-control/control-box.md) satisfy [its assumptions](../../../chemotactic-phase-field-tumour-control/assumptions-3.md), giving the [admissible controls](../../../chemotactic-phase-field-tumour-control/admissible-controls.md) $\mathcal U_{ad} = \{\mathbf u = (u_1,u_2) \in L^\infty(Q)^2 : \underline u_i \le u_i \le \hat u_i \text{ a.e. in } Q\}$.

Let $\bar{\mathbf u} \in \mathcal U_{ad}$, let $(\bar\mu,\bar\varphi,\bar\sigma)$ be a [strong solution of the state system](../../../chemotactic-phase-field-tumour-control/is-state-solution.md) for $\bar{\mathbf u}$ and let $(p,q,r)$ be a solution of [the adjoint system](../../../chemotactic-phase-field-tumour-control/is-adjoint-solution.md) for it. Assume that $\bar{\mathbf u}$ satisfies [the first-order optimality condition](../../../chemotactic-phase-field-tumour-control/satisfies-first-order-condition.md), and that for some $\delta, \tau > 0$ it satisfies [the second-order coercivity condition](../../../chemotactic-phase-field-tumour-control/is-second-order-coercive.md) (the source's (6.10)): the [second variation](../../../chemotactic-phase-field-tumour-control/second-variation.md) $D^2\mathcal J_{red}(\bar{\mathbf u})(\mathbf k,\mathbf k)$ is at least $\delta\lVert\mathbf k\rVert^2_{L^2(Q)^2}$ for every direction $\mathbf k$ of the [$\tau$-critical cone](../../../chemotactic-phase-field-tumour-control/critical-cone.md) $C_\tau(\bar{\mathbf u})$ and every linearized solution in the direction $\mathbf k$.

Then there are $\varepsilon_1, \varepsilon_2 > 0$ such that

$$
\mathcal J(\bar\varphi, \bar{\mathbf u}) + \varepsilon_1 \lVert\mathbf u - \bar{\mathbf u}\rVert^2_{L^2(Q)^2} \le \mathcal J(\varphi, \mathbf u)
$$

for every $\mathbf u \in \mathcal U_{ad}$ with $\lVert\mathbf u - \bar{\mathbf u}\rVert_{L^\infty(Q)^2} \le \varepsilon_2$ and every strong solution $(\mu,\varphi,\sigma)$ of the state system for $\mathbf u$. In particular $\bar{\mathbf u}$ is locally optimal among admissible controls in the $L^\infty(Q)^2$ topology.

## Remarks

The source's claims beyond the statement above. Its Theorem 6.1 does not repeat the coercivity condition (6.10) among its hypotheses, and prints its growth estimate

> $J_{red}(u) \ge J_{red}(\bar u) + \varepsilon_1 \lVert u - \bar u\rVert^2_{L^2(0,T;H)^2}$ for every $u \in \mathcal U$ such that $\lVert u - \bar u\rVert_{\mathcal U} \le \varepsilon_2$

— Colli, Signori and Sprekels, arXiv:2009.07574v2, Section 6, Theorem 6.1, where $\mathcal U = L^\infty(Q)^2$. Its proof begins "Given an arbitrary $u \in \mathcal U_{ad}$" and uses (6.10), which is stated just before the theorem, so the statement above takes (6.10) as a hypothesis and bounds the cost over $\mathcal U_{ad}$; the first-order condition controls admissible directions only.

The source's further results on this control problem are stated by the pages of the model: well-posedness of the state system with uniform separation by [Strong well-posedness of the chemotactic tumour system with uniform separation](../../../chemotactic-phase-field-tumour-control/exists-unique-state-solution.md) (Theorem 2.2), existence of a minimizer by [Existence of an optimal control for the chemotactic tumour model](../../../chemotactic-phase-field-tumour-control/exists-optimal-control.md) (Theorem 3.1), twice continuous Fréchet differentiability of the control-to-state map by [Twice continuously differentiable control-to-state map of the tumour model](../../../chemotactic-phase-field-tumour-control/exists-control-to-state-cont-diff.md) and the Lipschitz dependence of its derivatives by [Lipschitz dependence of the tumour linearized and bilinearized states on the control](../../../chemotactic-phase-field-tumour-control/derivatives-lipschitz.md) (Theorems 4.1–4.4), and the adjoint system and the first-order condition by [Well-posedness of the tumour adjoint system](../../../chemotactic-phase-field-tumour-control/exists-unique-adjoint-solution.md) and [First-order necessary optimality condition for chemotactic tumour control](../../../chemotactic-phase-field-tumour-control/first-order-necessary.md) (Theorems 5.1–5.3).

## Sources

- Pierluigi Colli, Andrea Signori and Jürgen Sprekels, "Second-order analysis of an optimal control problem in a phase field tumor growth model with singular potentials and chemotaxis", *ESAIM: Control, Optimisation and Calculus of Variations* 27 (2021), paper No. 73, <https://doi.org/10.1051/cocv/2021072>; read in arXiv:2009.07574v2, <https://arxiv.org/abs/2009.07574v2>: Section 1 (the state system and problem (CP)), Section 3 ((C1)–(C3)) and Section 6 ((C4), (6.1)–(6.10) and Theorem 6.1). The published version was not read, and its numbering was not compared with the preprint's.
