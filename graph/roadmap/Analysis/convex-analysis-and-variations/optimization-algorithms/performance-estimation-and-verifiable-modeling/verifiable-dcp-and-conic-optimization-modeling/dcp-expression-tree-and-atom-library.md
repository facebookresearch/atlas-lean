# DCP expression trees, atom specifications, and compliant problems

A DCP expression tree is an inductively defined syntax tree over real decision variables, numeric constants, affine operators, and verified convex or concave atoms whose nodes carry curvature, sign, and implied-domain annotations, forming a DCP-compliant optimization problem when the objective and every constraint satisfy the DCP grammar.

Fix a finite set of real decision variables $x \in \mathbb{R}^n$. A **DCP atom library** $\mathcal{A}$ is a collection of extended-real functions $\phi \colon \mathbb{R}^k \to \mathbb{R} \cup \{-\infty, +\infty\}$ (each either convex with extended value $+\infty$ outside $\operatorname{dom}\phi$, or concave with extended value $-\infty$ outside $\operatorname{dom}\phi$) paired with verified signatures $(\text{curv}(\phi), \text{sign}(\phi), (\text{mono}_i(\phi))_{i=1}^k)$. A **DCP expression tree** $e$ over $\mathcal{A}$ is generated inductively by:

- numeric constants $c \in \mathbb{R}$ ($\mathsf{const}$) and variable coordinates $x_j$ ($\mathsf{affine}$);
- affine combinations $\sum_{r=1}^m \alpha_r e_r + \beta$ with constant $\alpha_r, \beta \in \mathbb{R}$;
- atom applications $\phi(e_1, \dots, e_k)$ for $\phi \in \mathcal{A}$ and subexpressions $e_1, \dots, e_k$.

Each expression $e$ denotes an extended-real function $\llbracket e \rrbracket \colon \mathbb{R}^n \to \mathbb{R} \cup \{-\infty, +\infty\}$ on its **implied domain** (where all subexpressions lie in their enclosing atoms' effective domains). A **DCP-compliant optimization problem** consists of minimizing an expression $e_0$ with inferred curvature $\preceq \mathsf{convex}$ (or maximizing $e_0$ with curvature $\preceq \mathsf{concave}$) subject to inequality constraints $u_r \le v_r$ with $\text{curv}(u_r) \preceq \mathsf{convex}$ and $\text{curv}(v_r) \preceq \mathsf{concave}$, and equality constraints $p_s = q_s$ with $\text{curv}(p_s), \text{curv}(q_s) \preceq \mathsf{affine}$.

## Depends on

- [Disciplined Convex Programming curvature, sign, and monotonicity attributes](dcp-curvature-sign-and-monotonicity-algebra.md)

## Proof depends on

- [Disciplined Convex Programming curvature, sign, and monotonicity attributes](dcp-curvature-sign-and-monotonicity-algebra.md)

## Sources

- M. Grant, S. Boyd, and Y. Ye, "Disciplined convex programming," in *Global Optimization: From Theory to Implementation*, Springer, 2006, Section 3.2–3.3, [doi:10.1007/0-387-30528-9_7](https://doi.org/10.1007/0-387-30528-9_7).
- A. Agrawal, R. Verschueren, S. Diamond, and S. Boyd, "A rewriting system for convex optimization problems," *Journal of Control and Decision* 5(1):42–60, 2018, Section 2, [doi:10.1080/23307706.2017.1397554](https://doi.org/10.1080/23307706.2017.1397554).
