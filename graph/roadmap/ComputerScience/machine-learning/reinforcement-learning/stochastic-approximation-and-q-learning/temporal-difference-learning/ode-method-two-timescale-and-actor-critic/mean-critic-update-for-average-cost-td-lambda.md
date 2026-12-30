# Mean critic update and bias of TD($\lambda$) for average costs

Fix a policy $\mu$ in the setting of the page on the [gradient of the average cost](average-cost-policy-gradient.md), with $\bar\alpha$, $\eta$, $Q$ and $\psi$ for this policy. Suppose that the chain $Y_k=(X_k,U_k)$ of states and actions is irreducible, let $\tilde P$ be its transition matrix, and take it to be stationary and indexed by $k\in\mathbb Z$. In $L^2(\eta)$, with norm $\|\cdot\|$, let $\mathcal L_0$ be the space of functions with mean $0$. There is a finite $\kappa$ with $\|f\|\le\kappa\,\|(I-\tilde P)f\|$ for all $f\in\mathcal L_0$. Choose the additive constant so that $Q\in\mathcal L_0$.

Let $\phi(x,u)\in\mathbb R^m$ be features such that the components of $\hat\phi=\phi-\sum\eta\,\phi$ are linearly independent, and let $\Pi$ be the orthogonal projection of $\mathcal L_0$ onto their span. For $0\le\lambda<1$ and $r\in\mathbb R^m$ put

$$
Z_k=\sum_{l\ge0}\lambda^l\phi(Y_{k-l}),\qquad
d_k(r)=c(Y_k)-\bar\alpha+r^{\mathsf T}\phi(Y_{k+1})-r^{\mathsf T}\phi(Y_k),\qquad
M_\lambda=(1-\lambda)\sum_{j\ge0}\lambda^j\tilde P^{j+1}.
$$

1. $\mathbb E[d_k(r)Z_k]=\sum\eta\,\hat\phi\,(I-M_\lambda)(Q-r^{\mathsf T}\hat\phi)$.
2. This is an affine function of $r$ whose linear part $-G_\lambda$ satisfies $r^{\mathsf T}G_\lambda r>0$ for $r\ne0$. So it vanishes for exactly one $r_\lambda$.
3. If $2(1-\lambda)\kappa\le\lambda$, then $\|r_\lambda^{\mathsf T}\hat\phi-\Pi Q\|\le\dfrac{2(1-\lambda)\kappa}\lambda\,\|Q-\Pi Q\|$.
4. If moreover the components of $\psi$ are in the span of those of $\phi$, then

$$
\Bigl|\sum_{x,u}\eta\,(r_\lambda^{\mathsf T}\phi)\,\psi-\nabla\bar\alpha\Bigr|\le\frac{2(1-\lambda)\kappa}\lambda\,\|Q-\Pi Q\|\,\Bigl(\sum_{x,u}\eta\,|\psi|^2\Bigr)^{1/2} .
$$

So the critic with the parameter $r_\lambda$ gives the gradient of the average cost up to an error of order $1-\lambda$.

## Depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md)
- [Unique stationary distribution of a stochastic matrix with a state reachable from all](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-unique-stationary-of-reachable.md)

## Proof depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md), assertion 2
- [A transition matrix is nonexpansive in the stationary norm](../linear-function-approximation-and-gradient-td/stationary-norm-nonexpansiveness.md)
- [Poisson equation for a stochastic matrix with a unique stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/exists-sub-mul-vec-eq.md)

## Expansion

A good expansion adds a bound for $\kappa$ that is uniform for a family of policies with a common lower bound for the probability of reaching one state.

## Related topics

- [Mean update and negative definiteness for linear TD(λ)](../linear-function-approximation-and-gradient-td/linear-td-mean-update.md), for discounted problems

## Sources

- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143–1166, 2003, updates (3.1)–(3.2) (not read; unverified), for the critic.
- The statement in this form and its proof are derived here.
