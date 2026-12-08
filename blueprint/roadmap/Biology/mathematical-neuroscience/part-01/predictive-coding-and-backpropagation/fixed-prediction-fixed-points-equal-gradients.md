# Fixed prediction fixed points equal gradients

This page asks what the fixed points of predictive coding compute under the fixed prediction assumption, where predictions and Jacobians are frozen at their forward-pass values. It compares them with the quantities that backpropagation computes.

**Network and model.** A feedforward network of depth $L$ is given by differentiable maps $f_\ell(\,\cdot\,;\theta_\ell)$, $\ell = 1, \dots, L$, and the forward pass

$$\hat v_0 = x, \qquad \hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell), \qquad \hat y = \hat v_L,$$

with a differentiable loss $\mathcal L(\hat y, y)$ for a label $y$. Backpropagation computes $\delta_\ell = \partial \mathcal L / \partial \hat v_\ell$ by $\delta_\ell = \delta_{\ell+1}\, \partial f_{\ell+1}(\hat v_\ell; \theta_{\ell+1}) / \partial \hat v_\ell$ and the negative gradients $d\theta_\ell = -\delta_\ell\, \partial f_\ell(\hat v_{\ell-1}; \theta_\ell)/\partial \theta_\ell = -\partial \mathcal L / \partial \theta_\ell$ (errors are row vectors, Jacobians act on the right). Predictive coding interprets the network as a hierarchical Gaussian model $p(V_\ell = v_\ell \mid V_{\ell-1} = v_{\ell-1}) = \mathcal N(v_\ell; f_\ell(v_{\ell-1}; \theta_\ell), \Sigma_\ell)$, with $\Sigma_\ell = I$.

**Fixed prediction assumption.** Predictive coding infers beliefs $v_1, \dots, v_{L-1}$ about the hidden layers by steps $v_\ell \leftarrow v_\ell + \eta\, dv_\ell$ with step size $\eta$, and learns with updates $d\theta_\ell$. Under the fixed prediction assumption the predictions and Jacobians are replaced by their forward-pass values, and the beliefs are initialized at $v_\ell = \hat v_\ell$:

$$\epsilon_\ell = \hat v_\ell - v_\ell, \quad \epsilon_L = \frac{\partial \mathcal L(\hat v_L, y)}{\partial \hat v_L}, \quad dv_\ell = \epsilon_\ell - \epsilon_{\ell+1} \frac{\partial f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})}{\partial \hat v_\ell}, \quad d\theta_\ell = -\epsilon_\ell \frac{\partial f_\ell(\hat v_{\ell-1}; \theta_\ell)}{\partial \theta_\ell},$$

where the formulas for $\epsilon_\ell$ and $dv_\ell$ hold for $\ell = 1, \dots, L-1$ and the one for $d\theta_\ell$ for $\ell = 1, \dots, L$. The output error $\epsilon_L$ is held fixed. This applies to any differentiable loss. A fixed point of the inference dynamics is a set of beliefs $v^*$ with $dv_\ell = 0$ for $\ell = 1, \dots, L-1$. The errors at $v^*$ are written $\epsilon^*_\ell$, with $\epsilon^*_L = \epsilon_L$.

**Theorem.** Under the fixed prediction assumption every fixed point of the inference dynamics satisfies
$$\epsilon^*_\ell = \delta_\ell = \frac{\partial \mathcal L(\hat y, y)}{\partial \hat v_\ell}, \qquad d\theta_\ell = -\frac{\partial \mathcal L(\hat y, y)}{\partial \theta_\ell}, \qquad \ell = 1, \dots, L.$$

## Expansion

Setting $dv_\ell = 0$ gives the backward recursion $\epsilon^*_\ell = \epsilon^*_{\ell+1} J_{\ell+1}$, where $J_{\ell+1}$ is the Jacobian of $f_{\ell+1}$. Under the fixed prediction assumption $J_{\ell+1}$ is evaluated at the forward pass, where $\hat v_{\ell+1} = f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})$ holds. So the chain rule collapses the product, and the recursion is literally the backward pass started from the fixed $\epsilon_L = \delta_L$.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, section on the fixed prediction assumption, Eq (12) and the fixed-point derivation after Algorithm 3, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
