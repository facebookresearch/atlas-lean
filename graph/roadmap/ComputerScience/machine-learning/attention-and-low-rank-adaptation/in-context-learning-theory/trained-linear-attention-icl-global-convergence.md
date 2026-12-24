# Global convergence of gradient flow on linear self-attention for ICL

Despite nonconvexity of the bilinear parameterizations, gradient flow on the population in-context risk of single-layer linear self-attention converges globally to the optimal preconditioned-GD predictor from structured small initialization.

Consider a single-layer linear self-attention model parameterized by value and key-query matrices $(W^{PV}, W^{KQ})$ trained by continuous-time gradient flow on the noiseless ($\sigma = 0$) Gaussian in-context linear regression population risk $\mathcal{R}_{\mathrm{ICL}}(W^{PV}, W^{KQ})$ with covariate covariance $\Lambda \succ 0$ and task prior $w \sim \mathcal{N}(0, I_d)$.

Under the structured initialization of Zhang, Frei, and Bartlett (Assumption 3: $W^{PV}(0)$ and $W^{KQ}(0)$ initialized in the block-diagonal invariant subspace with scale $\sigma_{\mathrm{init}} > 0$ satisfying $\sigma_{\mathrm{init}}^2 \|\Gamma\|_{\mathrm{op}} \sqrt{d} < 2$, where $\Gamma = (1 + \frac{1}{n})\Lambda + \frac{\operatorname{tr}(\Lambda)}{n} I_d$):

1. **Global convergence despite nonconvexity (Theorem 4).** Gradient flow stays within the invariant block subspace and converges as $t \to +\infty$ to a global minimizer $(W^{PV}_*, W^{KQ}_*)$ of the nonconvex population risk $\mathcal{R}_{\mathrm{ICL}}$, realizing the exact optimal single-step preconditioned gradient descent predictor with preconditioner $\Gamma^*$ equal to $(\frac{n+1}{n}\Lambda + c I_d)^{-1}$ where $c = \operatorname{tr}(\Lambda) / n$.
2. **Task-shift generalization and covariate-shift sensitivity (Theorem 5, Corollary 6, and Section 4.2).** The trained linear-attention predictor generalizes across shifts in the task-weight prior (Theorem 5 and Corollary 6), whereas as analyzed in Section 4.2, scaling test covariates by $c \ne 1$ yields predictions near $c^2 x_{\mathrm{query}}^\top w$ rather than the true target $x_{\mathrm{query}}^\top w$, demonstrating failure under covariate shift.

## Depends on

- [Picard iterates converge](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md)
- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)
- [Global minimizers of single-layer linear attention implement preconditioned GD](optimal-single-layer-linear-attention-preconditioned-gd.md)

## Proof depends on


- [Picard iterates converge](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md)
- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)
- [Global minimizers of single-layer linear attention implement preconditioned GD](optimal-single-layer-linear-attention-preconditioned-gd.md)
- [Exact quartic risk on the linear-attention block subspace](linear-attention-restricted-quartic-risk.md)
- [Exact test risk of the preconditioned predictor under task shift](linear-attention-task-shift-risk.md)
- [Prediction limit under a change of covariate covariance](linear-attention-covariate-shift-limit.md)

## Expansion

1. **Fourth-moment risk.** The Gaussian moment identity and the exact quartic on the scalar–matrix block subspace are established. A closed-form population-risk polynomial for the unrestricted reparameterization, allowing nonzero off-diagonal blocks, remains to be established.
2. **Invariant subspace and Lyapunov decay (Theorem 4).** Prove that the full gradient flow preserves the zero off-diagonal blocks under Assumption 3 and that the trajectory is bounded. Establish the strict Polyak–Łojasiewicz estimate along that trajectory and use it to show that the Frobenius residual of the parameter product from $\Gamma^{-1}$ vanishes and the factors converge to the stated minimizer.
3. **Distribution-shift evaluation.** Theorem 5's per-task squared-error identity for an unchanged covariate law and Section 4.2's prediction limit for a changed covariance, including the scaling example, are established. Corollary 6's quantitative same-prior guarantee remains: derive its test prompt-length threshold and the training-length error floor of order $N^{-2}$ for the original Gaussian task prior.

## Sources

- R. Zhang, S. Frei, and P. L. Bartlett, *Trained transformers learn linear models in-context*, Journal of Machine Learning Research 25(49) (2024), 1–55, Theorems 4 and 5, Corollary 6, and Section 4.2. <https://jmlr.org/papers/v25/23-1042.html>
