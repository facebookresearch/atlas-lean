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


Uniform nondegeneracy states the lower bound on the centered critic features, and the compatible projection identity shows that replacing the differential action value by its stationary orthogonal projection onto the critic span leaves the policy-gradient pairing unchanged. The remaining steps are to identify the frozen-policy TD(1) fixed point and bound the TD($\lambda$) bias, show that the fast critic tracks its moving fixed point under Markov noise, and use perturbed gradient descent to obtain the almost-sure bounds on the gradient liminf.

## Depends on

- [Policy gradient theorem](../../policy-gradient-theorem.md)
- [Uniform nondegeneracy of centered critic features](uniform-nondegeneracy-of-centered-critic-features.md)

## Proof depends on

- [Policy gradient theorem](../../policy-gradient-theorem.md)
- [Score pairing under compatible critic projection](score-pairing-under-compatible-critic-projection.md)

## Sources

- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143-1166, 2003, Assumptions 2.1 and 3.1-3.3, updates (3.1)-(3.2) and Theorems 2.2 and 3.4. [web.mit.edu](https://web.mit.edu/jnt/www/Papers/J094-03-kon-actors.pdf)
