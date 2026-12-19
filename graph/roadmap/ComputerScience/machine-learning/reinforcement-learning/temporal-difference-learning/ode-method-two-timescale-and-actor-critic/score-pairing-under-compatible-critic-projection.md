# Score pairing under compatible critic projection

**Lemma (Konda and Tsitsiklis, discussion following Assumption 3.1).** In a finite average-cost Markov decision problem, fix a parameter $\theta\in\mathbb R^n$ of a positive differentiable policy $\mu_\theta(u\mid x)$. Write $\eta_\theta$ for the stationary law of the state-action pair $(X,U)$ and $P_\theta$ for the one-step transition operator on state-action functions under the fixed policy. For the one-stage cost $c$, let $\bar\alpha(\theta)=\mathbb E_{\eta_\theta}[c(X,U)]$ and let $Q_\theta$ solve $Q_\theta=c-\bar\alpha(\theta)+P_\theta Q_\theta$, with the scalar average cost subtracted at every state-action pair.

Let $\psi_\theta(x,u)=\nabla_\theta\log\mu_\theta(u\mid x)$ be the policy score. Suppose the span $\Phi_\theta$ of the critic features contains every coordinate function of $\psi_\theta$, and let $\Pi^\Phi_\theta$ denote orthogonal projection onto $\Phi_\theta$ in $L^2(\eta_\theta)$. Then

$$
\mathbb E_{\eta_\theta}\big[(\Pi^\Phi_\theta Q_\theta)(X,U)\,\psi_\theta(X,U)\big]
=\mathbb E_{\eta_\theta}\big[Q_\theta(X,U)\,\psi_\theta(X,U)\big].
$$

Thus the projected action value can replace the differential action value in the stationary policy-gradient formula.

## Depends on

- [Policy gradient theorem](../../policy-gradient-theorem.md)

## Sources

- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143–1166, 2003, §3, p. 1147, discussion following Assumption 3.1; §4.1, p. 1152, equation (4.4). [web.mit.edu](https://web.mit.edu/jnt/www/Papers/J094-03-kon-actors.pdf)
