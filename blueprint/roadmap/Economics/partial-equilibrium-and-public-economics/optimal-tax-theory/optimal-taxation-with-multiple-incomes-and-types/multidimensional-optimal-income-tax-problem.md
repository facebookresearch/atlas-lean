# The multidimensional optimal income tax problem

A unit mass of taxpayers differs in a type $\mathbf w = (w_1, \dots, w_p)$ in a closed convex type space $\mathcal W \subset \mathbb{R}^p$,
distributed with a twice continuously differentiable density $f$ that is positive on $\mathcal W$. Taxpayers choose $n$ incomes (tax bases)
$\mathbf x = (x_1, \dots, x_n) \in \mathbb{R}^n_+$, pay a tax $T(\mathbf x)$ and consume $c = \sum_{i=1}^n x_i - T(\mathbf x)$. Preferences are given by
a thrice continuously differentiable utility $\mathcal U(c, \mathbf x; \mathbf w)$ on $\mathbb{R}^{n+1}_+ \times \mathcal W$, with $\mathcal U_c > 0$ and
$\mathcal U_{x_i} < 0$, weakly concave in $(c, \mathbf x)$ and with indifference sets $c = \mathcal C(u, \mathbf x; \mathbf w)$ strictly convex in $\mathbf x$,
where $\mathcal C(\cdot, \mathbf x; \mathbf w)$ is the inverse of $\mathcal U(\cdot, \mathbf x; \mathbf w)$.

A taxpayer of type $\mathbf w$ solves

$$U(\mathbf w) = \max_{\mathbf x} \mathcal U\big(\sum_i x_i - T(\mathbf x), \mathbf x; \mathbf w\big),$$

with solution $\mathbf X(\mathbf w)$ and
consumption $C(\mathbf w) = \sum_i X_i(\mathbf w) - T(\mathbf X(\mathbf w))$. The marginal rate of substitution between income $i$ and consumption is

$$\mathcal S^i(c, \mathbf x; \mathbf w) = -\mathcal U_{x_i}/\mathcal U_c > 0,$$

and the first-order conditions are

$$\mathcal S^j(C(\mathbf w), \mathbf X(\mathbf w); \mathbf w) = 1 - T_{x_j}(\mathbf X(\mathbf w))$$

for $j = 1, \dots, n$.

The government chooses the tax function $T(\cdot)$, taking the taxpayers' choices above into account, to maximize

$$\int_{\mathcal W} \Phi(U(\mathbf w); \mathbf w) f(\mathbf w)\,d\mathbf w,$$

where $\Phi(u; \mathbf w)$ is twice continuously differentiable,
increasing and weakly concave in $u$, subject to

$$\int_{\mathcal W} T(\mathbf X(\mathbf w)) f(\mathbf w)\,d\mathbf w - E \ge 0$$

for exogenous spending $E \ge 0$. With
$\lambda > 0$ the multiplier of this constraint, the *welfare weight* of type $\mathbf w$ is

$$g(\mathbf w) = \Phi_u(U(\mathbf w); \mathbf w)\,\mathcal U_c(C(\mathbf w), \mathbf X(\mathbf w); \mathbf w)/\lambda \ge 0.$$

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Kevin Spiritus, Étienne Lehmann, Sander Renes and Floris T. Zoutman, "Optimal taxation with multiple incomes and types", *Theoretical Economics* 20(2) (2025), 543–581, <https://doi.org/10.3982/TE5479>, Section 2.1 (taxpayers, the program (1), (2) and the first-order conditions (3)) and Section 2.2 (the budget constraint (4),
  the objective (5) and the welfare weights (6)).
