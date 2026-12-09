# Global reparametrization of linear ODE models

This page concerns parametric ODE models whose right-hand sides are linear. It asks whether such a model always admits a reparametrization with globally identifiable parameters and the same input-output equations, what form that reparametrization takes, and whether the reparametrization algorithm finds it.

**Setting.** A parametric ODE model

$$\Sigma(\bar\alpha):\quad \bar x'=\bar f(\bar x,\bar\alpha,\bar u),\qquad \bar y=\bar g(\bar x,\bar\alpha,\bar u),$$

has states $\bar x$, unknown parameters $\bar\alpha$, inputs $\bar u$ and outputs $\bar y$. The model is *linear* when $\bar f$ and $\bar g$ are linear in $\bar x$ and $\bar u$, with coefficients in $\mathbb Q(\bar\alpha)$. Its *input-output (IO) equations* are the differential polynomial relations among $\bar y,\bar u$ and their derivatives obtained by eliminating $\bar x$. A parameter function is (locally or globally) *IO-identifiable* if it is determined, locally or uniquely, by the coefficients of the IO-equations.

A *reparametrization* consists of new parameters $\bar\beta$, algebraic over $\mathbb Q(\bar\alpha)$, and new states $\bar w$, algebraic over $\mathbb Q(\bar x,\bar\alpha,\bar u,\bar u',\dots)$. They must satisfy $\bar w'=\bar F(\bar w,\bar\beta,\bar u,\dots)$ and $\bar y=\bar G(\bar w,\bar\beta,\bar u,\dots)$ for rational $\bar F,\bar G$ with $|\bar F|=|\bar w|$ and $|\bar G|=|\bar y|$, and the new system must have the same IO-equations as $\Sigma(\bar\alpha)$. The reparametrization is *globally IO-identifiable* if every entry of $\bar\beta$ is globally IO-identifiable. It is *obtained by a linear change of state variables* if the new states $\bar w$ are linear combinations of the states $\bar x$.

*The algorithm* is the reparametrization algorithm of [Reparametrization algorithm for rational ODEs](reparametrization-algorithm-for-rational-odes.md). It computes Lie derivatives of the outputs along the vector field, uses them to pick new states as combinations that are expressible through identifiable coefficients, and checks that the Jacobian of the change of variables is non-degenerate.

**Theorem.** Every model in which $\bar f$ and $\bar g$ are linear has a globally IO-identifiable reparametrization obtained by a linear change of state variables, and the algorithm finds it.

## Sources

- N. Meshkat, A. Ovchinnikov, T. Scanlon, "Algorithm to find new identifiable reparametrizations of parametric rational ODE models", *IEEE Transactions on Automatic Control* 70(10) (2025), 6688–6703, Theorem 2 (Section V-A), <https://doi.org/10.1109/tac.2025.3565058> (preprint arXiv:2310.03057).
