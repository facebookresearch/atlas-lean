# Second-order sufficient conditions for sparse optimal control of a phase-field tumour model with logarithmic potential

This page is an overview of the source's logarithmic-potential tumour model, sparse control
problem and optimality results. The definitions and individual statements are recorded on the pages
below.

## Model and state analysis

- [Data of the tumour growth system](../../system-data.md)
- [Control pair of the tumour model](../../control-2.md)
- [Assumptions (A1)–(A5) on the system data](../../assumptions-4.md)
- [Admissible tumour control](../../is-admissible-6.md)
- [Logarithmic potential](../../log-potential.md)
- [The logarithmic potential is a singular potential](../../is-singular-potential-log-potential.md)
- [Strong solution of the state system](../../is-strong-solution-3.md)
- [Existence and uniqueness of strong solutions](../../strong-solution-exists-unique.md)
- [Uniform separation of the tumour fraction from the pure phases](../../strong-solution-separated.md)

## Cost, adjoint system and first-order results

- [Cost data of the sparse tumour control problem](../../cost-data-3.md)
- [Assumptions (C1)–(C2) on the cost data](../../assumptions-2-2.md)
- [Cost functional of the sparse tumour control problem](../../cost-9.md)
- [Locally optimal control in $L^\infty$](../../is-local-minimizer.md)
- [Weak solution of the adjoint system](../../is-adjoint-solution-3.md)
- [Existence and uniqueness of the adjoint state](../../adjoint-solution-exists-unique.md)
- [Sparsity term of the cost](../../l1-cost.md)
- [Subgradient of the sparsity term](../../is-l1-subgradient.md)
- [First-order optimality system](../../satisfies-first-order.md)
- [First-order necessary condition](../../first-order-necessary.md)
- [Full sparsity of locally optimal controls](../../full-sparsity.md)

## Second-order condition and quadratic growth

- [Linearized state system](../../is-linearized-solution-4.md)
- [Feasible direction at a box-constrained control](../../is-feasible-direction.md)
- [Directional derivative of the sparsity term](../../l1-dir-deriv.md)
- [First variation of the smooth cost](../../first-variation.md)
- [Critical direction for the second-order condition](../../is-critical-direction.md)
- [Second variation of the smooth cost](../../second-variation.md)
- [Squared $L^2(Q)^2$ norm of a control](../../control-norm-sq.md)
- [Second-order sufficient condition and quadratic growth](../../quadratic-growth-of-second-order.md)

## Remarks

The source's claims beyond the results above. On the open bounded-control set from (A6), the
control-to-state map from $L^\infty(Q)^2$ into the strong-solution space $Y$ of (2.12)–(2.13) is
twice continuously Fréchet differentiable; its first derivative is the unique solution of the
linearized system and extends continuously to $L^2(Q)^2$ directions. (Immediately after Lemma 2.4,
citing Colli–Signori–Sprekels 2021, Theorem 4.4; Remarks 2.5 and 2.7.)

Pointwise, a critical direction vanishes wherever
$|-hp^*+b_3u_1^*|\ne\kappa$, with analogous conditions for the second component and sign
restrictions at active bounds and sparsity switches. The nonsmooth $L^1$ term contributes to the
second-order sufficiency argument through its convexity. The proof of quadratic growth argues by
contradiction, normalizes a violating sequence and uses continuity of the first variation along
strongly convergent controls and weakly convergent directions (Corollary 4.2), continuity of the
second variation without its $b_3\lVert v\rVert^2$ term (Lemma 4.3, which assumes $b_3=0$), and weak
lower semicontinuity of that norm term. Uniform separation of the phase field from $\pm1$ keeps the
logarithmic potential and its derivatives bounded. (Section 3.3, Remark 3.5, Theorem 3.6 and the
Appendix.)

## Sources

- Jürgen Sprekels, Fredi Tröltzsch, "Second-Order Sufficient Conditions in the Sparse Optimal Control of a Phase Field Tumor Growth Model with Logarithmic Potential", *ESAIM: Control, Optimisation and Calculus of Variations* 30 (2024), 13, <https://doi.org/10.1051/cocv/2023084>. Published version of arXiv:2306.06389, cited next; locators there refer to the arXiv version.
- Jürgen Sprekels, Fredi Tröltzsch, "Second-order sufficient conditions in the sparse optimal control of a phase field tumor growth model with logarithmic potential", arXiv:2306.06389v1 (2023): problem (CP), Theorem 2.2, Lemma 2.4, Remarks 2.5 and 2.7, adjoint system (3.1)–(3.14), Theorems 3.2, 3.4 and 3.6, Remark 3.5, Corollary 4.2 and Lemma 4.3. <https://doi.org/10.48550/arXiv.2306.06389>
