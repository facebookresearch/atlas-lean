# Hidden-layer precisions do not change learning

This page asks whether weighting hidden-layer prediction errors by precision matrices changes the errors and parameter updates at the fixed point of inference. The setting is predictive coding under the fixed prediction assumption.

**Network and model.** A feedforward network of depth $L$ is given by differentiable maps $f_\ell(\,\cdot\,;\theta_\ell)$, $\ell = 1, \dots, L$, and the forward pass

$$\hat v_0 = x, \qquad \hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell), \qquad \hat y = \hat v_L,$$

with a differentiable loss $\mathcal L(\hat y, y)$ for a label $y$. Errors are row vectors, and Jacobians act on the right. Predictive coding interprets the network as a hierarchical Gaussian model $p(V_\ell = v_\ell \mid V_{\ell-1} = v_{\ell-1}) = \mathcal N(v_\ell; f_\ell(v_{\ell-1}; \theta_\ell), \Sigma_\ell)$. Here $\Sigma_\ell$ is the covariance matrix of layer $\ell$.

**Fixed prediction assumption with precisions.** Beliefs $v_1, \dots, v_{L-1}$ about the hidden layers start at $v_\ell = \hat v_\ell$ and are updated by $v_\ell \leftarrow v_\ell + \eta\, dv_\ell$ with step size $\eta$. Predictions and Jacobians are fixed at their forward-pass values. Let $P_\ell = \Sigma_\ell^{-1}$ be symmetric precision matrices for the hidden layers. The precision-weighted errors are $\tilde\epsilon_\ell = (\hat v_\ell - v_\ell) P_\ell$ for $\ell < L$, and $\tilde\epsilon_L = \partial \mathcal L(\hat y, y)/\partial \hat y$ is held fixed. They replace the errors $\epsilon_\ell = \hat v_\ell - v_\ell$ in the updates

$$dv_\ell = \tilde\epsilon_\ell - \tilde\epsilon_{\ell+1} \frac{\partial f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})}{\partial \hat v_\ell}, \qquad d\theta_\ell = -\tilde\epsilon_\ell \frac{\partial f_\ell(\hat v_{\ell-1}; \theta_\ell)}{\partial \theta_\ell},$$

for $\ell = 1, \dots, L-1$ and $\ell = 1, \dots, L$ respectively. A fixed point is a set of beliefs with $dv_\ell = 0$ for every hidden layer. The precision-weighted errors there are written $\tilde\epsilon^*_\ell$, and $d\theta_\ell$ denotes the updates there.

**Theorem.** Under the fixed prediction assumption, let $P_\ell = \Sigma_\ell^{-1}$ be symmetric precision matrices for the hidden layers and use precision-weighted errors $\tilde\epsilon_\ell = (\hat v_\ell - v_\ell) P_\ell$ in place of $\epsilon_\ell$ ($\ell < L$), with $\tilde\epsilon_L = \partial \mathcal L(\hat y, y)/\partial \hat y$. If the fixed point exists and is unique, then $\tilde\epsilon^*_\ell = \partial \mathcal L/\partial \hat v_\ell$ and $d\theta_\ell = -\partial \mathcal L/\partial \theta_\ell$, whatever the $P_\ell$.

## Expansion

Setting $dv_\ell = 0$ gives the backward recursion $\tilde\epsilon^*_\ell = \tilde\epsilon^*_{\ell+1} J_{\ell+1}$, where $J_{\ell+1}$ is the Jacobian of $f_{\ell+1}$ evaluated at the forward pass. This is the backward pass started from the fixed output error. Precision weighting changes only the variable in which the recursion is written, not the recursion itself, which is why hidden-layer precisions drop out.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, section on precision matrices in hidden layers, fixed-point derivation and its conclusion, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
