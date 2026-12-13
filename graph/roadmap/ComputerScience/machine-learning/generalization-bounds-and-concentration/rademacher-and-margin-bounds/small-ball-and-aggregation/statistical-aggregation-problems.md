# Model-selection, convex, and linear aggregation problems

Given a finite dictionary of $M$ candidate predictors, Tsybakov's three aggregation problems ask for a data-driven predictor whose excess squared risk matches the best single dictionary element, the best convex combination, or the best linear combination up to an optimal minimax penalty.

Let $(\mathcal{X} \times \mathbb{R}, P)$ be a probability space with $Y = f^*(X) + \xi$, where $f^* \in L^2(P_X)$, $\mathbb{E}[\xi \mid X] = 0$, $\mathbb{E}[\xi^2 \mid X] \le \sigma^2$, and let $\mathcal{D} = \{f_1, \dots, f_M\} \subseteq L^2(P_X)$ be a finite dictionary of $M \ge 2$ measurable functions. For a weight vector $\theta \in \mathbb{R}^M$, write $f_\theta = \sum_{j=1}^M \theta_j f_j$ and $R(f) = \mathbb{E}_P[(f(X) - Y)^2]$.

Given a constraint set $\Theta \subseteq \mathbb{R}^M$, the **aggregation problem** over $\Theta$ seeks an estimator $\hat{f}_n$ (not necessarily of the form $f_\theta$ with $\theta \in \Theta$) constructed from $n$ i.i.d. observations $(X_1, Y_1), \dots, (X_n, Y_n) \sim P$ that minimizes the **excess risk over the oracle** $\mathbb{E}[R(\hat{f}_n)] - \inf_{\theta \in \Theta} R(f_\theta)$. The three canonical cases are:

- **Model-selection (MS) aggregation:** $\Theta_{\mathrm{MS}} = \{e_1, \dots, e_M\}$ (competing with $\min_{1 \le j \le M} R(f_j)$).
- **Convex (C) aggregation:** $\Theta_{\mathrm{C}} = \Delta_M = \{\theta \in [0, 1]^M : \sum_{j=1}^M \theta_j = 1\}$ (the probability simplex).
- **Linear (L) aggregation:** $\Theta_{\mathrm{L}} = \mathbb{R}^M$ (the full linear span of $\mathcal{D}$).

A positive sequence $\psi_n(M)$ is the **optimal rate of aggregation** over $\Theta$ if it is both achievable uniformly over bounded dictionaries and matched up to a constant factor by a minimax lower bound.

## Depends on

- [Expected risk](../../risk.md)

## Proof depends on

- [Expected risk](../../risk.md)

## Sources

- A. B. Tsybakov, *Optimal rates of aggregation*, Learning Theory and Kernel Machines (COLT 2003), Lecture Notes in Computer Science 2777, 303–313, Section 2. <https://doi.org/10.1007/978-3-540-45167-9_23>
- P. Rigollet and A. B. Tsybakov, *Sparse estimation by exponential weighting*, Statistical Science 27(4) (2012), 558–575, Section 2. <https://doi.org/10.1214/12-STS393>
