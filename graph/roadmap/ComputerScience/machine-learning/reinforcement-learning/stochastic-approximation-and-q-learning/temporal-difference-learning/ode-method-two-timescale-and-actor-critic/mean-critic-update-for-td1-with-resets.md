# Mean critic update of TD(1) with resets for average costs

Fix a policy $\mu$ in the setting of the page on the [gradient of the average cost](average-cost-policy-gradient.md), with $\bar\alpha$, $\eta$, $Q$ and $\psi$ for this policy, and let $Y_k=(X_k,U_k)$, $k\in\mathbb Z$, be the stationary chain of states and actions. Fix a state $x^\ast$ and features $\phi(x,u)\in\mathbb R^m$. Let $T_k$ be the last time $l\le k$ with $X_l=x^\ast$, and put

$$
Z_k=\sum_{l=T_k}^k\phi(Y_l),\qquad
d_k(r)=c(Y_k)-\bar\alpha+r^{\mathsf T}\phi(Y_{k+1})-r^{\mathsf T}\phi(Y_k)\qquad(r\in\mathbb R^m).
$$

For a function $f$ on $\mathcal X\times\mathcal U$ write $f(x^\ast)=\sum_u\mu(u\mid x^\ast)f(x^\ast,u)$ and $\eta f=\sum\eta f$.

1. $\mathbb E[d_k(r)Z_k]=\eta\bigl(\phi\,(f_r-f_r(x^\ast))\bigr)$ with $f_r=Q-r^{\mathsf T}\phi$.
2. If this is $0$ for $r=\bar r$ and the components of $\psi$ are in the span of those of $\phi$, then $\nabla\bar\alpha=\sum_{x,u}\eta\,(\bar r^{\mathsf T}\phi)\,\psi$, without any bias.
3. The linear part of the affine function in assertion 1 is $-G$ with, for $q=r^{\mathsf T}\phi$,

$$
r^{\mathsf T}Gr=\eta\bigl((q-\eta q)^2\bigr)+(\eta q)\bigl(\eta q-q(x^\ast)\bigr).
$$

If $\eta\phi=0$, then this is $\|q\|^2$ in $L^2(\eta)$. In general it can be negative, even if the components of $\phi-\eta\phi$ are linearly independent: this happens for two states $x^\ast,y$ with all transition probabilities equal to $\frac12$, one action, and $m=1$, $\phi(x^\ast)=3$, $\phi(y)=1$, where $r^{\mathsf T}Gr=-r^2$.

In the last example the mean update $r\mapsto r+\gamma\,\mathbb E[d_k(r)Z_k]$ moves away from its fixed point for every $\gamma>0$. So a proof that the critic converges has to use a further property of the features, such as $\eta\phi=0$.

## Depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md)
- [Unique stationary distribution of a stochastic matrix with a state reachable from all](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-unique-stationary-of-reachable.md)

## Proof depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md), assertion 2
- [Optional stopping for martingales at a bounded stopping time](../../../../../../Probability/martingales/optional-stopping-theorem/expected-stopped-value-eq-zero.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Poisson equation for a stochastic matrix with a unique stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/exists-sub-mul-vec-eq.md)

## Expansion

A good expansion adds a page for the regeneration formula that expresses the stationary mean of $d_kZ_k$ by the time until the next visit of $x^\ast$.

## Sources

- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143–1166, 2003, updates (3.1)–(3.2) (not read; unverified), for the critic.
- The statement in this form and its proof are derived here.
