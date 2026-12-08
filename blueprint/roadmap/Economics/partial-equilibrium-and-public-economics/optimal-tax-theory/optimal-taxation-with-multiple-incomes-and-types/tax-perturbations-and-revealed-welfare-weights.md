# Tax perturbations and revealed welfare weights

In the [multidimensional optimal income tax problem](multidimensional-optimal-income-tax-problem.md), perturbing the schedule $T$ in a
direction $R$ (thrice continuously differentiable) by a magnitude $t$ gives the schedule $T - tR$ and the perturbed choice
$\widetilde{\mathbf X}^R(\mathbf w, t)$ solving

$$\widetilde U^R(\mathbf w, t) = \max_{\mathbf x} \mathcal U\big(\sum_i x_i - T(\mathbf x) + tR(\mathbf x), \mathbf x; \mathbf w\big).$$

*Assumption 1 (regular tax schedule)*: (i) $T$ is thrice continuously differentiable; (ii) for each type, the second-order conditions hold
strictly: the matrix

$$[\mathcal S^i_{x_j} + \mathcal S^j \mathcal S^i_c + T_{x_i x_j}]_{i,j}$$

is positive definite at $(C(\mathbf w), \mathbf X(\mathbf w))$; (iii) for
each type,

$$\mathbf x \mapsto \mathcal U(\sum_i x_i - T(\mathbf x), \mathbf x; \mathbf w)$$

has a single global maximum.

The *income response* $\partial X_i(\mathbf w)/\partial \rho$ is $\partial_t \widetilde X^R_i(\mathbf w, 0)$ for the lump-sum direction $R \equiv 1$, and the
*compensated response* $\partial X_i(\mathbf w)/\partial \tau_j$ is $\partial_t \widetilde X^R_i(\mathbf w, 0)$ for the direction $R(\mathbf x) = x_j - X_j(\mathbf w)$, which
changes type $\mathbf w$'s $j$th marginal tax rate but not its tax liability. (The source shows that under Assumption 1 these derivatives
exist; that result is not stated here.) Let $\mathcal X = \mathbf X(\mathcal W)$ be the income space, $h$ the joint density of incomes on
$\mathcal X$, and $\overline g(\mathbf x)$, $\overline{\partial X_i/\partial \rho}(\mathbf x)$ and $\overline{\partial X_i/\partial \tau_j}(\mathbf x)$ the means of
$g$, $\partial X_i/\partial \rho$ and $\partial X_i/\partial \tau_j$ among taxpayers with $\mathbf X(\mathbf w) = \mathbf x$.

*Assumption 2*: $p \ge n$, the income space $\mathcal X$ has dimension $n$, and $h$ and these means are continuously differentiable on $\mathcal X$.

The *revealed marginal welfare weights* of the schedule $T$ are

$$\widehat g(\mathbf x) = 1 - \sum_{i=1}^n T_{x_i}(\mathbf x)\,\overline{\frac{\partial X_i}{\partial \rho}}(\mathbf x) + \frac{1}{h(\mathbf x)}
\sum_{1 \le i, j \le n} \frac{\partial}{\partial x_j}\Big[T_{x_i}(\mathbf x)\,\overline{\frac{\partial X_i}{\partial \tau_j}}(\mathbf x)\,h(\mathbf x)\Big],
\qquad \mathbf x \in \mathcal X,\ h(\mathbf x) > 0.$$

The source obtains this expression by solving the Euler–Lagrange condition of its optimal tax characterization (its Proposition 1) for the
welfare weights; that characterization is not stated here.

## Depends on

- [The multidimensional optimal income tax problem](multidimensional-optimal-income-tax-problem.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Kevin Spiritus, Étienne Lehmann, Sander Renes and Floris T. Zoutman, "Optimal taxation with multiple incomes and types", *Theoretical Economics* 20(2) (2025), 543–581, <https://doi.org/10.3982/TE5479>, Section 3: the perturbed program (7), Assumption 1, the definitions of the responses after (9), the income space and
  sufficient statistics before Assumption 2, Assumption 2, and the revealed weights (13). The restriction to points with $h(\mathbf x) > 0$ is added so that the formula is defined.
