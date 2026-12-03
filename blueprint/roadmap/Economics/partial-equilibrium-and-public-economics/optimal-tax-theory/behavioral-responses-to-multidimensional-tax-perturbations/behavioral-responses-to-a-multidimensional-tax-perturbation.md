# Behavioral responses to a multidimensional tax perturbation

In the [multidimensional optimal income tax problem](../optimal-taxation-with-multiple-incomes-and-types/multidimensional-optimal-income-tax-problem.md), let the schedule $T$ satisfy Assumption 1 of
[tax perturbations and revealed welfare weights](../optimal-taxation-with-multiple-incomes-and-types/tax-perturbations-and-revealed-welfare-weights.md), fix a type $\mathbf w$ and a thrice continuously differentiable direction $R$,
and for $t$ near $0$ let $\widetilde{\mathbf X}^R(\mathbf w, t)$ be the global maximizer of

$$\mathbf x \mapsto \mathcal U\big(\sum_i x_i - T(\mathbf x) + tR(\mathbf x), \mathbf x; \mathbf w\big).$$

Suppose that $\mathbf X(\mathbf w)$ is interior to $\mathbb{R}^n_+$, that $\widetilde{\mathbf X}^R(\mathbf w, t) \to \mathbf X(\mathbf w)$ as $t \to 0$, and that for $t$ near $0$ the maximizer satisfies the
first-order conditions

$$\mathcal S^i\Big(\sum_k x_k - T(\mathbf x) + tR(\mathbf x), \mathbf x; \mathbf w\Big) = 1 - T_{x_i}(\mathbf x) + tR_{x_i}(\mathbf x), \qquad i = 1, \dots, n.$$

Let $A$ be the positive definite matrix

$$[\mathcal S^i_{x_j} + \mathcal S^j \mathcal S^i_c + T_{x_i x_j}]_{i,j}$$

of Assumption 1(ii) at $(C(\mathbf w), \mathbf X(\mathbf w))$ and
$\mathcal S_c = (\mathcal S^1_c, \dots, \mathcal S^n_c)$ there. Then $t \mapsto \widetilde{\mathbf X}^R(\mathbf w, t)$ is continuously differentiable near $0$, and

$$\partial_t \widetilde{\mathbf X}^R(\mathbf w, 0) = A^{-1}\big(\nabla R(\mathbf X(\mathbf w)) - \mathcal S_c\, R(\mathbf X(\mathbf w))\big).$$

In particular the income responses are $\partial \mathbf X(\mathbf w)/\partial\rho = -A^{-1}\mathcal S_c$, the compensated responses are $\partial \mathbf X(\mathbf w)/\partial\tau_j = A^{-1} e_j$, and

$$\partial_t \widetilde X^R_i(\mathbf w, 0) = \frac{\partial X_i(\mathbf w)}{\partial\rho}\,R(\mathbf X(\mathbf w)) + \sum_{j=1}^n \frac{\partial X_i(\mathbf w)}{\partial\tau_j}\,R_{x_j}(\mathbf X(\mathbf w)).$$

## Proof

Let

$$G_i(\mathbf x, t) = \mathcal S^i\big(\sum_k x_k - T(\mathbf x) + tR(\mathbf x), \mathbf x; \mathbf w\big) - 1 + T_{x_i}(\mathbf x) - tR_{x_i}(\mathbf x)$$

on a neighborhood of $(\mathbf X(\mathbf w), 0)$ in the
interior. Since $\mathcal U$ is thrice continuously differentiable with $\mathcal U_c > 0$, $\mathcal S^i = -\mathcal U_{x_i}/\mathcal U_c$ is twice continuously differentiable, and $T$, $R$
are thrice continuously differentiable, so $G$ is of class $C^1$ (indeed $C^2$). At $t = 0$, $G(\mathbf X(\mathbf w), 0) = 0$ is the taxpayer's first-order condition, and
using $1 - T_{x_j} = \mathcal S^j$ there,

$$\partial G_i/\partial x_j = \mathcal S^i_{x_j} + \mathcal S^i_c \mathcal S^j + T_{x_i x_j} = A_{ij},$$

so $D_{\mathbf x}G$ is invertible. Also

$$\partial G_i/\partial t = \mathcal S^i_c R(\mathbf x) - R_{x_i}(\mathbf x).$$

By the [implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md), there are neighborhoods $J$ of $0$ and $B$ of $\mathbf X(\mathbf w)$ and a
$C^1$ map $\mathbf g : J \to B$ with $G(\mathbf x, t) = 0 \iff \mathbf x = \mathbf g(t)$ on $B \times J$, and

$$\mathbf g'(0) = -A^{-1}\,\partial_t G(\mathbf X(\mathbf w), 0) = A^{-1}(\nabla R - \mathcal S_c R)$$

at
$\mathbf X(\mathbf w)$. For $t$ near $0$, $\widetilde{\mathbf X}^R(\mathbf w, t) \in B$ by the assumed convergence and solves $G = 0$ by the assumed first-order conditions, so
$\widetilde{\mathbf X}^R(\mathbf w, t) = \mathbf g(t)$; this gives the differentiability and the formula. For $R \equiv 1$, $\nabla R = 0$ and $R = 1$; for $R(\mathbf x) = x_j - X_j(\mathbf w)$,
$\nabla R = e_j$ and $R(\mathbf X(\mathbf w)) = 0$; and the general formula is linear in $(R(\mathbf X(\mathbf w)), \nabla R(\mathbf X(\mathbf w)))$, which gives the decomposition.

## Depends on

- [The multidimensional optimal income tax problem](../optimal-taxation-with-multiple-incomes-and-types/multidimensional-optimal-income-tax-problem.md)
- [Tax perturbations and revealed welfare weights](../optimal-taxation-with-multiple-incomes-and-types/tax-perturbations-and-revealed-welfare-weights.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- Kevin Spiritus, Étienne Lehmann, Sander Renes and Floris T. Zoutman, "Optimal taxation with multiple incomes and types", *Theoretical Economics* 20(2) (2025), 543–581, <https://doi.org/10.3982/TE5479>, Section 3.1: the perturbed program (7), the first-order conditions (8), Assumption 1 and equation (9), with the
  derivation in Appendix A.2. The convergence of the global maximizer as $t \to 0$ and its first-order conditions for $t$ near $0$, which the
  source describes as households updating their choices so that (8) remains satisfied, are stated as hypotheses.
