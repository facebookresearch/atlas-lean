# The first-order mechanism design program with multiple types

In the [multidimensional optimal income tax problem](multidimensional-optimal-income-tax-problem.md), an allocation
$\mathbf w \mapsto (C(\mathbf w), \mathbf X(\mathbf w))$ is *incentive compatible* if

$$U(\mathbf w) = \mathcal U(C(\mathbf w), \mathbf X(\mathbf w); \mathbf w) \ge \mathcal U(C(\hat{\mathbf w}), \mathbf X(\hat{\mathbf w}); \mathbf w)$$

for all
$\mathbf w, \hat{\mathbf w} \in \mathcal W$. The *first-order incentive constraints* are

$$U_{w_i}(\mathbf w) = \mathcal U_{w_i}(C(\mathbf w), \mathbf X(\mathbf w); \mathbf w)$$

for all
$\mathbf w$ and $i = 1, \dots, p$, and the first-order mechanism design program maximizes the Lagrangian

$$\int_{\mathcal W} \big\{\sum_i X_i(\mathbf w) - C(\mathbf w) + \Phi(U(\mathbf w); \mathbf w)/\lambda\big\} f(\mathbf w)\,d\mathbf w - E$$

over continuously differentiable
allocations satisfying them.

*Assumption 3*: the allocation $\mathbf w \mapsto (C(\mathbf w), \mathbf X(\mathbf w))$ is continuously differentiable and incentive compatible.

The program is split into two stages. The *resource-maximization subprogram* is

$$\mathcal R(u, \mathbf z; \mathbf w) = \max_{x_1, \dots, x_n} \sum_{i=1}^n x_i - \mathcal C(u, \mathbf x; \mathbf w) \quad \text{subject to} \quad z_i = \mathcal U_{w_i}(\mathcal C(u, \mathbf x; \mathbf w), \mathbf x; \mathbf w),\ i = 1, \dots, p,$$

the most resources that can be extracted from type $\mathbf w$ given its utility $u$ and utility gradient $\mathbf z$; with

$$L(u, \mathbf z; \mathbf w, \lambda) = \big(\mathcal R(u, \mathbf z; \mathbf w) + \Phi(u; \mathbf w)/\lambda\big) f(\mathbf w) - E,$$

the government chooses the utility profile
$\mathbf w \mapsto U(\mathbf w)$ to maximize

$$\int_{\mathcal W} L(U(\mathbf w), U_{w_1}(\mathbf w), \dots, U_{w_p}(\mathbf w); \mathbf w, \lambda)\,d\mathbf w.$$

As the source explains,
choosing the utility profile first builds in the implementability condition $U_{w_i w_j} = U_{w_j w_i}$, which an allocation chosen directly
need not satisfy when $p \ge 2$.

*Assumption 4*: the subprogram has a single solution

$$\mathbb X_1(u, \mathbf z; \mathbf w), \dots, \mathbb X_n(u, \mathbf z; \mathbf w)$$

for each $(u, \mathbf z; \mathbf w)$, twice
continuously differentiable in $(u, \mathbf z; \mathbf w)$.

*Assumption 4′*: $n = p$, and the map

$$(u, \mathbf x; \mathbf w) \mapsto \big(\mathcal U_{w_1}(\mathcal C(u, \mathbf x; \mathbf w), \mathbf x; \mathbf w), \dots,
\mathcal U_{w_p}(\mathcal C(u, \mathbf x; \mathbf w), \mathbf x; \mathbf w)\big)$$

is twice continuously differentiable and, for fixed $(u, \mathbf w)$, a bijection in $\mathbf x$
with invertible Jacobian; it is a multidimensional single-crossing condition.

## Depends on

- [The multidimensional optimal income tax problem](multidimensional-optimal-income-tax-problem.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Kevin Spiritus, Étienne Lehmann, Sander Renes and Floris T. Zoutman, "Optimal taxation with multiple incomes and types", *Theoretical Economics* 20(2) (2025), 543–581, <https://doi.org/10.3982/TE5479>, Section 4: the incentive constraints (16), the first-order incentive constraints (17), the Lagrangian (18), Assumption 3, the
  two-stage program (19)–(21) and the discussion of implementability after it, Assumption 4 and Assumption 4′.
