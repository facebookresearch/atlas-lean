# Quadratic economy with dispersed information

A continuum of agents each choose $k \in \mathbb{R}$. Payoffs are $u = U(k, K, \sigma_k, \theta)$, where $K$ is the
mean and $\sigma_k$ the cross-sectional standard deviation of actions, $\theta \in \mathbb{R}$ is the fundamental, and
$U$ is a quadratic function with $U_{k\sigma} = U_{K\sigma} = U_{\theta\sigma} = 0$ and $U_\sigma(k, K, 0, \theta) = 0$
for all $(k, K, \theta)$; so dispersion has only a second-order, nonstrategic external effect. The source assumes

$$U_{kk} < 0,\qquad -\frac{U_{kK}}{U_{kk}} < 1,\qquad U_{kk} + 2U_{kK} + U_{KK} < 0,\qquad U_{kk} + U_{\sigma\sigma} < 0,\qquad U_{k\theta} \ne 0 .$$

Information: $\theta$ is normal with mean $\mu$ and variance $\sigma_\theta^2$; agent $i$ observes a private signal
$x_i = \theta + \xi_i$ and all agents observe a public signal $y = \theta + \varepsilon$, where $\xi_i$ (variance
$\sigma_x^2$, idiosyncratic) and $\varepsilon$ (variance $\sigma_y^2$) are normal with mean zero and independent of
one another and of $\theta$, and $\sigma_\theta, \sigma_x, \sigma_y > 0$. Posteriors follow from
[Normal–Normal conjugacy](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md) applied twice. From the public signal alone (prior $N(\mu, \sigma_\theta^2)$, observation variance $\sigma_y^2$), the
posterior is $N(z, \sigma_z^2)$ with

$$z = \lambda y + (1-\lambda)\mu,\qquad \lambda = \frac{\sigma_\theta^2}{\sigma_\theta^2 + \sigma_y^2} = \frac{\sigma_y^{-2}}{\sigma_z^{-2}},\qquad \sigma_z^{-2} = \sigma_y^{-2} + \sigma_\theta^{-2}.$$

Since $x_i$ and $y$ are independent given $\theta$, the posterior given $(x_i, y)$ is obtained by updating $N(z, \sigma_z^2)$ with the observation $x_i$
of variance $\sigma_x^2$: it is normal with mean

$$\frac{\sigma_x^2 z + \sigma_z^2 x_i}{\sigma_z^2 + \sigma_x^2} = (1 - \delta)x_i + \delta z,\qquad \delta = \frac{\sigma_z^{-2}}{\sigma_z^{-2} + \sigma_x^{-2}} = \frac{\sigma_y^{-2} + \sigma_\theta^{-2}}{\sigma_x^{-2} + \sigma_y^{-2} + \sigma_\theta^{-2}} \in (0, 1).$$

Conditional laws are determined only almost everywhere; throughout, $P(\cdot \mid x, y)$ and $P(\cdot \mid y)$ denote these normal laws for every
$(x, y)$, the version given by the explicit [normal posterior kernel](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/normal-posterior-kernel.md), which [disintegrates the joint law](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/comp-prod-normal-posterior-kernel.md).

A *strategy* is a Borel function $k : \mathbb{R}^2 \to \mathbb{R}$ with $\mathbb{E}[k(x_i, y)^2] < \infty$, so that every integral below is finite. It induces
$K(\theta, y) = \int k(x, y)\, dP(x \mid \theta, y)$ and

$$\sigma_k(\theta, y) = \bigl[\int (k(x, y) - K(\theta, y))^2\, dP(x\mid\theta,y)\bigr]^{1/2} ,$$

where $P(x \mid \theta, y) = N(\theta, \sigma_x^2)$. An *equilibrium* is a
strategy such that, for all $(x, y)$, $k(x, y)$ maximizes

$$\mathbb{E}[U(k', K(\theta, y), \sigma_k(\theta, y), \theta) \mid x, y]$$

over $k'$. An *efficient allocation* is a strategy maximizing ex ante utility

$$\mathbb{E}u = \int\int U(k(x,y), K(\theta,y), \sigma_k(\theta,y), \theta)\, dP(x\mid\theta,y)\, dP(\theta,y).$$

The derived quantities are as follows.

- The equilibrium degree of coordination is $\alpha = U_{kK}/(-U_{kk})$, so $\alpha < 1$.
- The complete-information equilibrium $\kappa(\theta)$ is the unique solution of $U_k(\kappa, \kappa, 0, \theta) = 0$: since $U$ is quadratic,
  $k \mapsto U_k(k, k, 0, \theta)$ is affine with slope $U_{kk} + U_{kK} = U_{kk}(1 - \alpha) < 0$.

- Welfare is

    $$W(K, \sigma_k, \theta) = U(K, K, \sigma_k, \theta) + \tfrac12 U_{kk}\sigma_k^2 .$$

    This is the cross-sectional mean of $U(k, K, \sigma_k, \theta)$ when
  actions have mean $K$ and standard deviation $\sigma_k$: $U$ is quadratic in $k$ with $U_{k\sigma} = 0$, so the exact expansion around $k = K$ has a
  first-order term with mean zero and the second-order term $\tfrac12 U_{kk}(k - K)^2$. Hence $W_{KK} = U_{kk} + 2U_{kK} + U_{KK} < 0$ and
  $W_{\sigma\sigma} = U_{kk} + U_{\sigma\sigma} < 0$.

- The first-best allocation $\kappa^*(\theta)$ is the unique solution of $W_K(\kappa^*, 0, \theta) = 0$, since $K \mapsto W_K(K, 0, \theta)$ is affine with slope
  $W_{KK} < 0$.

- The optimal degree of coordination is $\alpha^* = 1 - W_{KK}/W_{\sigma\sigma}$.

## Depends on

None.

## Proof depends on

- [Normal–Normal conjugacy with known variance](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md)
- [Candidate posterior kernel of the normal–normal model](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/normal-posterior-kernel.md)
- [Disintegration of the Normal–Normal joint law](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/comp-prod-normal-posterior-kernel.md)

## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>:
    - Section 2.1 (payoffs, equation (2) and the restrictions on $U$);
    - Section 2.2 (signals, equation (3));
    - Definitions 1 and 3, equation (5), the paragraph before Proposition 1, and the definitions of $W$, $\kappa^*$ and $\alpha^*$ before Proposition 2 and in equation (10).
