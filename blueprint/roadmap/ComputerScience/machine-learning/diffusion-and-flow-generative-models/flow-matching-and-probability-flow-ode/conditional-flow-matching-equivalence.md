# Conditional flow matching objective equivalence

Regressing a neural velocity field $v_\theta(t, x)$ against tractable conditional velocity fields $u_t(x \mid z)$ yields the exact same $\theta$-gradients as regressing against the intractable marginal velocity field $u_t(x)$.

In the setting of a marginal probability path $p_t(x) = \int p_t(x \mid z)\, dq(z)$ with $p_t(x) > 0$ for all $t \in [0, 1]$ and $x \in \mathbb{R}^d$, and marginal velocity field $u_t(x) = \mathbb{E}[u_t(X_t \mid Z) \mid X_t = x]$, let $v_\theta : [0, 1] \times \mathbb{R}^d \to \mathbb{R}^d$ be a parameterized velocity model such that $v_\theta$, $u_t$, and $u_t(\cdot \mid z)$ are square-integrable over $t \sim \operatorname{Unif}([0, 1])$, $Z \sim q$, and $X_t \mid Z = z \sim p_t(\cdot \mid z)$.

Define the **Flow Matching (FM)** and **Conditional Flow Matching (CFM)** objectives by

$$
\mathcal{L}_{\mathrm{FM}}(\theta) = \mathbb{E}_{t, X_t \sim p_t}\Bigl[\bigl\|v_\theta(t, X_t) - u_t(X_t)\bigr\|_2^2\Bigr],
$$

$$
\mathcal{L}_{\mathrm{CFM}}(\theta) = \mathbb{E}_{t, Z \sim q, X_t \sim p_t(\cdot \mid Z)}\Bigl[\bigl\|v_\theta(t, X_t) - u_t(X_t \mid Z)\bigr\|_2^2\Bigr].
$$

Then $\mathcal{L}_{\mathrm{FM}}$ and $\mathcal{L}_{\mathrm{CFM}}$ are equal up to a constant independent of $\theta$ (Lipman et al., Theorem 2):

$$
\mathcal{L}_{\mathrm{CFM}}(\theta) = \mathcal{L}_{\mathrm{FM}}(\theta) + C.
$$

Consequently $\nabla_\theta \mathcal{L}_{\mathrm{CFM}}$ and $\nabla_\theta \mathcal{L}_{\mathrm{FM}}$ coincide wherever differentiable, and both objectives share the exact same set of global minimizers. The proof applies the tower property of conditional expectation to show that $\mathbb{E}[v_\theta^\top u_t(X_t \mid Z)]$ equals $\mathbb{E}[v_\theta^\top u_t(X_t)]$.

## Expansion

Derived here, not stated by Lipman et al.: the constant is the conditional variance $C = \mathbb{E}\bigl[\|u_t(X_t \mid Z) - u_t(X_t)\|_2^2\bigr] \ge 0$.

## Depends on

- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)
- [Marginal velocity field generates the marginal probability path](marginal-velocity-field-generates-marginal-path.md)

## Proof depends on

- [Probability paths, flow maps, and the continuity equation](probability-path-and-continuity-equation.md)
- [Marginal velocity field generates the marginal probability path](marginal-velocity-field-generates-marginal-path.md)

## Sources

- Y. Lipman, R. T. Q. Chen, H. Ben-Hamu, M. Nickel, and M. Le, *Flow matching for generative modeling*, Eleventh International Conference on Learning Representations (ICLR 2023), Theorem 2. <https://openreview.net/forum?id=PqvMRDCJT9t>
