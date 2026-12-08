# Output precision re-weights the gradient

This page asks how a precision matrix on the output layer changes the fixed-point parameter updates of predictive coding. The setting is the fixed prediction assumption with the squared loss.

**Network and model.** A feedforward network of depth $L$ is given by differentiable maps $f_\ell(\,\cdot\,;\theta_\ell)$, $\ell = 1, \dots, L$, and the forward pass

$$\hat v_0 = x, \qquad \hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell), \qquad \hat y = \hat v_L,$$

with the squared loss $\mathcal L(\hat y, y) = \tfrac12 \lVert \hat y - y \rVert^2$ for a label $y$, so $\partial \mathcal L/\partial \hat y = \hat v_L - y$. Errors are row vectors, and Jacobians act on the right. The Jacobian of the network output $\hat y$ with respect to $\theta_\ell$ along the forward pass is $\partial \hat y/\partial \theta_\ell$. Predictive coding interprets the network as a hierarchical Gaussian model $p(V_\ell = v_\ell \mid V_{\ell-1} = v_{\ell-1}) = \mathcal N(v_\ell; f_\ell(v_{\ell-1}; \theta_\ell), \Sigma_\ell)$ with covariance matrices $\Sigma_\ell$.

**Fixed prediction assumption with precisions.** Beliefs $v_1, \dots, v_{L-1}$ start at $v_\ell = \hat v_\ell$ and are updated by $v_\ell \leftarrow v_\ell + \eta\, dv_\ell$ with step size $\eta$. Predictions and Jacobians are fixed at their forward-pass values. The hidden layers have symmetric precision matrices $P_\ell = \Sigma_\ell^{-1}$ and precision-weighted errors $\tilde\epsilon_\ell = (\hat v_\ell - v_\ell) P_\ell$ for $\ell < L$. The output layer has a symmetric precision matrix $P_L$, and its error $\tilde\epsilon_L$ is held fixed. The updates are

$$dv_\ell = \tilde\epsilon_\ell - \tilde\epsilon_{\ell+1} \frac{\partial f_{\ell+1}(\hat v_\ell; \theta_{\ell+1})}{\partial \hat v_\ell}, \qquad d\theta_\ell = -\tilde\epsilon_\ell \frac{\partial f_\ell(\hat v_{\ell-1}; \theta_\ell)}{\partial \theta_\ell},$$

and the fixed-point updates are the $d\theta_\ell$ at beliefs with $dv_\ell = 0$ for every hidden layer.

**Theorem.** Under the fixed prediction assumption with hidden-layer precisions $P_\ell$, for the squared loss with an output precision, $\tilde\epsilon_L = (\hat v_L - y) P_L$, the fixed-point updates become $d\theta_\ell = -\frac{\partial \mathcal L}{\partial \hat y} P_L \frac{\partial \hat y}{\partial \theta_\ell}$: only the output precision re-weights the gradient.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, section on precision matrices in hidden layers, final paragraph on precision matrices in the output layer, <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
