# Reparametrization algorithm for rational ODEs

This page asks whether, for a parametric ODE model with rational right-hand sides, one can always compute new parameters and new states that are identifiable from the model's input-output equations while keeping those equations. It also asks when the new states and a globally identifiable choice can be obtained.

**Setting.** A parametric ODE model

$$\Sigma(\bar\alpha):\quad \bar x'=\bar f(\bar x,\bar\alpha,\bar u),\qquad \bar y=\bar g(\bar x,\bar\alpha,\bar u),$$

has states $\bar x$, unknown parameters $\bar\alpha$, inputs $\bar u$, outputs $\bar y$, and rational right-hand sides over $\mathbb Q(\bar\alpha)$. Its *input-output (IO) equations* are the differential polynomial relations among $\bar y,\bar u$ and their derivatives obtained by eliminating $\bar x$. A parameter function is (locally or globally) *IO-identifiable* if it is determined, locally (up to finitely many values) or uniquely, by the coefficients of the IO-equations. The **local IO-identifiable reparametrization problem** asks for new parameters $\bar\beta$, algebraic over $\mathbb Q(\bar\alpha)$, and new states $\bar w$, algebraic over $\mathbb Q(\bar x,\bar\alpha,\bar u,\bar u',\dots)$, with the following properties. First, $\bar w'=\bar F(\bar w,\bar\beta,\bar u,\dots)$ and $\bar y=\bar G(\bar w,\bar\beta,\bar u,\dots)$ for rational $\bar F,\bar G$ with $|\bar F|=|\bar w|$ and $|\bar G|=|\bar y|$; the new system may have fewer states than the original. Second, every entry of $\bar\beta$ is at least locally IO-identifiable. Third, the new system has the same IO-equations as $\Sigma(\bar\alpha)$. A solution is a *globally IO-identifiable reparametrization* if every entry of $\bar\beta$ is globally IO-identifiable.

The *order in the outputs* of the $s$-th IO-equation is the highest order $n_s$ of a derivative of $\bar y$ that occurs in it. The *dimension* of the model is its number $|\bar x|$ of states. The *Lie derivatives* of a model are the expressions of $\bar y,\bar y',\bar y'',\dots$ as rational functions of its states, its parameters and $\bar u,\bar u',\dots$. They are obtained by differentiating the output equation along the vector field. Their *monomial support* is the set of monomials in the states and inputs that occur in them.

**Theorem.** There is an algorithm solving the local IO-identifiable reparametrization problem for every such rational model. If the orders of the IO-equations in the outputs sum to the dimension of the model, the new states are algebraic functions of $\bar x$ and $\bar\alpha$; and if a globally IO-identifiable reparametrization exists whose Lie derivatives have monomial support contained in that of the original model's Lie derivatives, the algorithm finds it.

## Expansion

The IO-equations of a model depend on $\bar\alpha$ only through finitely many coefficient functions; these generate the field of IO-identifiable functions, so the task is to rewrite the dynamics with parameters in that field. The algorithm computes Lie derivatives of the outputs along the vector field, uses them to pick new states as combinations that are expressible through identifiable coefficients, and checks that the Jacobian of the change of variables is non-degenerate.

## Sources

- N. Meshkat, A. Ovchinnikov, T. Scanlon, "Algorithm to find new identifiable reparametrizations of parametric rational ODE models", *IEEE Transactions on Automatic Control* 70(10) (2025), 6688–6703, Theorem 1 (Section III), <https://doi.org/10.1109/tac.2025.3565058> (preprint arXiv:2310.03057).
