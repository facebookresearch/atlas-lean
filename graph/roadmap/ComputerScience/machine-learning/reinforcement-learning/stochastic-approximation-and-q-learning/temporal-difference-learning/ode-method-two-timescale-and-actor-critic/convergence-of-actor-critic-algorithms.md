# Convergence of actor-critic algorithms with compatible features

Two-timescale actor-critic for finite average-cost Markov decision problems, with a TD critic whose features span the compatible features and a slower policy-gradient actor, drives the gradient of the average cost to zero along a subsequence.

**Theorem (convergence of actor-critic algorithms).** Let a Markov decision problem with finite state space $\mathcal{X}$, finite action space $\mathcal{U}$ and one-stage costs $c(x, u)$ be equipped with randomized policies $\mu_\theta(u \mid x)$, $\theta \in \mathbb{R}^n$, and let $P(\theta)$ be the state transition matrix under $\mu_\theta$. Assume:

- (a) $\mu_\theta(u \mid x) > 0$ for all $x, u, \theta$;
- (b) for every $(x, u)$, $\theta \mapsto \mu_\theta(u \mid x)$ is twice differentiable, and $\psi_\theta(x, u) = \nabla_\theta \ln \mu_\theta(u \mid x)$ is bounded with bounded first derivative;
- (c) for every $\theta$, the chains $\{X_k\}$ and $\{(X_k, U_k)\}$ are irreducible and aperiodic, with stationary distributions $\pi_\theta$ and $\eta_\theta(x, u) = \pi_\theta(x)\mu_\theta(u \mid x)$;
- (d) there are an integer $N$, a state $x^*$ and $\epsilon_0 > 0$ with $\sum_{k=1}^{N} [P(\theta_1) \cdots P(\theta_k)]_{x x^*} \ge \epsilon_0$ for all $x$ and all $\theta_1, \dots, \theta_N$.

Let $\bar\alpha(\theta)$ be the average cost of $\mu_\theta$, which the actor minimizes. The critic uses features $\phi_\theta(x, u) \in \mathbb{R}^m$ such that $\theta \mapsto \phi_\theta(x, u)$ is bounded and differentiable with bounded derivative, the span of the components of $\phi_\theta$ contains the components of $\psi_\theta$, and, with $\hat\phi_\theta = \phi_\theta - \sum_{\bar x, \bar u} \eta_\theta(\bar x, \bar u) \phi_\theta(\bar x, \bar u)$, there is $a > 0$ with $\| r^\top \hat\phi_\theta \|_\theta^2 \ge a |r|^2$ for all $r$ and $\theta$, where $\|\cdot\|_\theta$ is the norm of $L^2(\eta_\theta)$. Along one sample path $(\hat X_k, \hat U_k)$, with $\hat U_{k+1}$ drawn from $\mu_{\theta_k}(\cdot \mid \hat X_{k+1})$, the critic updates

$$
\alpha_{k+1} = \alpha_k + \gamma_k \bigl( c(\hat X_{k+1}, \hat U_{k+1}) - \alpha_k \bigr), \qquad r_{k+1} = r_k + \gamma_k d_k \hat Z_k, \qquad d_k = c(\hat X_k, \hat U_k) - \alpha_k + r_k^\top \phi_{\theta_k}(\hat X_{k+1}, \hat U_{k+1}) - r_k^\top \phi_{\theta_k}(\hat X_k, \hat U_k),
$$

with the TD(1) trace $\hat Z_{k+1} = \phi_{\theta_k}(\hat X_{k+1}, \hat U_{k+1})$ if $\hat X_{k+1} = x^*$ and $\hat Z_{k+1} = \hat Z_k + \phi_{\theta_k}(\hat X_{k+1}, \hat U_{k+1})$ otherwise, or the TD($\lambda$) trace $\hat Z_{k+1} = \lambda \hat Z_k + \phi_{\theta_k}(\hat X_{k+1}, \hat U_{k+1})$ with $0 < \lambda < 1$, and the actor updates

$$
\theta_{k+1} = \theta_k - \beta_k \, \Gamma(r_k) \, \bigl( r_k^\top \phi_{\theta_k}(\hat X_{k+1}, \hat U_{k+1}) \bigr) \, \psi_{\theta_k}(\hat X_{k+1}, \hat U_{k+1}) .
$$

Assume the steps $\beta_k, \gamma_k > 0$ are deterministic and nonincreasing with $\sum_k \beta_k = \sum_k \gamma_k = \infty$, $\sum_k \beta_k^2 < \infty$, $\sum_k \gamma_k^2 < \infty$ and $\sum_k (\beta_k / \gamma_k)^{\mathsf d} < \infty$ for some $\mathsf d > 0$, and that the actor normalization $\Gamma : \mathbb{R}^m \to (0, \infty)$ satisfies, for a constant $C > 0$: $|r| \Gamma(r) \le C$ for all $r$; $|r \Gamma(r) - \hat r \Gamma(\hat r)| \le C |r - \hat r|$ for all $r, \hat r$; and $\inf_{|r| \le R} \Gamma(r) > 0$ for every $R > 0$. For example, $\Gamma(r) = 1/(1 + |r|)$ satisfies all three with $C = 1$. Then:

1. with the TD(1) critic, $\liminf_{k} \|\nabla \bar\alpha(\theta_k)\| = 0$ with probability one;
2. for every $\varepsilon > 0$ there is $\lambda$ sufficiently close to $1$ such that with the TD($\lambda$) critic, $\liminf_k \|\nabla \bar\alpha(\theta_k)\| < \varepsilon$ with probability one.

Since the actor subtracts the step, the update is gradient descent on the average cost; for an average-reward formulation the sign of the actor step is reversed.

## Expansion

The policy-gradient theorem gives $\nabla \bar\alpha(\theta) = \sum_{x, u} \eta_\theta(x, u) Q_\theta(x, u) \psi_\theta(x, u)$, so only the projection of the differential action-value function onto the span of $\psi_\theta$ matters, which a critic whose features span $\psi_\theta$ estimates without bias for $\lambda = 1$. On the fast timescale the critic tracks the TD fixed point for the current $\theta$, with a bias of order $1 - \lambda$; the conditions on $\Gamma$ enter in three places: boundedness of $r\Gamma(r)$ bounds the actor step, which the critic's tracking argument needs; the Lipschitz bound on $r \mapsto r\Gamma(r)$ makes the error from replacing $r_k$ by the critic limit $\bar r(\theta_k)$ vanish; and the positive lower bound of $\Gamma$ on bounded sets, applied at the critic limits $\bar r(\theta)$, which are bounded because the critic's linear system is uniformly well conditioned, keeps the expected actor step a positive multiple of the gradient in the descent inequality for $\bar\alpha$; and the uniform reachability of $x^*$ gives uniform mixing over $\theta$. On the slow timescale the actor is a perturbed stochastic gradient method on $\bar\alpha$. The gradient formula with compatible features and the mean critic update for a fixed policy have pages, listed under the proof dependencies. Pages still needed: the two-timescale tracking argument with Markov noise, uniformly in $\theta$, and the convergence of perturbed stochastic gradient descent. For the TD(1) critic, first check in the source which assumption on the features makes the mean update stable, since the [page on this critic](mean-critic-update-for-td1-with-resets.md) has an example in which linear independence of the centred features is not enough.

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Unique stationary distribution of a stochastic matrix with a state reachable from all](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-unique-stationary-of-reachable.md)

## Proof depends on

- [Gradient of the average cost of a finite Markov decision problem](average-cost-policy-gradient.md)
- [Mean critic update and bias of TD($\lambda$) for average costs](mean-critic-update-for-average-cost-td-lambda.md)
- [Mean critic update of TD(1) with resets for average costs](mean-critic-update-for-td1-with-resets.md)

## Related topics

- [Policy gradient theorem](../../../policy-gradient-theorem.md), for discounted problems

## Sources

- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143-1166, 2003, Assumptions 2.1 and 3.1-3.3, updates (3.1)-(3.2) and Theorems 2.2 and 3.4. [web.mit.edu](https://web.mit.edu/jnt/www/Papers/J094-03-kon-actors.pdf)
