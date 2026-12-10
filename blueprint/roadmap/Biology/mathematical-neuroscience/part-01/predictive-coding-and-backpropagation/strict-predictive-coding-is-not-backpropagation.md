# Strict predictive coding is not backpropagation

This page asks whether the fixed points of strict predictive coding reproduce the errors and parameter updates of backpropagation. The setting is a feedforward network trained with the squared loss.

**Network and model.** A feedforward network of depth $L$ is given by differentiable maps $f_\ell(\,\cdot\,;\theta_\ell)$, $\ell = 1, \dots, L$, and the forward pass

$$\hat v_0 = x, \qquad \hat v_\ell = f_\ell(\hat v_{\ell-1}; \theta_\ell), \qquad \hat y = \hat v_L,$$

with a differentiable loss $\mathcal L(\hat y, y)$ for a label $y$. Backpropagation computes $\delta_\ell = \partial \mathcal L / \partial \hat v_\ell$ by $\delta_\ell = \delta_{\ell+1}\, \partial f_{\ell+1}(\hat v_\ell; \theta_{\ell+1}) / \partial \hat v_\ell$ and the negative gradients $d\theta_\ell = -\delta_\ell\, \partial f_\ell(\hat v_{\ell-1}; \theta_\ell)/\partial \theta_\ell = -\partial \mathcal L / \partial \theta_\ell$ (errors are row vectors, Jacobians act on the right). Predictive coding interprets the network as a hierarchical Gaussian model $p(V_\ell = v_\ell \mid V_{\ell-1} = v_{\ell-1}) = \mathcal N(v_\ell; f_\ell(v_{\ell-1}; \theta_\ell), \Sigma_\ell)$, with $\Sigma_\ell = I$.

**Strict predictive coding.** For beliefs $v_1, \dots, v_{L-1}$ (with $v_0 = x$) define the prediction errors $\epsilon_\ell = f_\ell(v_{\ell-1}; \theta_\ell) - v_\ell$ for $\ell < L$, the output error $\epsilon_L = f_L(v_{L-1}; \theta_L) - y$ for the squared loss $\mathcal L = \tfrac12 \lVert \hat y - y \rVert^2$, and the free energy $F = \tfrac12 \sum_{\ell=1}^{L} \lVert \epsilon_\ell \rVert^2$. Inference is gradient descent $v_\ell \leftarrow v_\ell + \eta\, dv_\ell$ with step size $\eta$ and

$$dv_\ell = -\frac{\partial F}{\partial v_\ell} = \epsilon_\ell - \epsilon_{\ell+1} \frac{\partial f_{\ell+1}(v_\ell; \theta_{\ell+1})}{\partial v_\ell},$$

and learning uses $d\theta_\ell = -\partial F/\partial \theta_\ell = -\epsilon_\ell\, \partial f_\ell(v_{\ell-1}; \theta_\ell)/\partial \theta_\ell$. A fixed point $v^* = (v^*_1, \dots, v^*_{L-1})$ of the inference dynamics is a set of beliefs with $dv_\ell = 0$ for $\ell = 1, \dots, L-1$, and $\epsilon^*_\ell$ denotes the prediction errors evaluated at $v^*$.

**Theorem.** At any fixed point $v^*$ of the inference dynamics ($dv_\ell = 0$),
$$\epsilon^*_\ell = \epsilon^*_{\ell+1} \frac{\partial f_{\ell+1}(v^*_\ell; \theta_{\ell+1})}{\partial v^*_\ell}, \qquad \ell = 1, \dots, L-1,$$
so $\epsilon^*_{L-1} = \partial \mathcal L(\tilde v^*_L, y)/\partial v^*_{L-1}$ with $\tilde v^*_L = f_L(v^*_{L-1}; \theta_L)$, but for $\ell \le L-2$ the product of Jacobians evaluated at the beliefs $v^*$ does not collapse by the chain rule, because in general $v^*_\ell \ne f_\ell(v^*_{\ell-1}; \theta_\ell)$. The beliefs equal the forward pass exactly when all hidden errors vanish; the fixed-point equations then give $\delta_\ell = 0$ and $\partial \mathcal L/\partial \theta_\ell = 0$ for every hidden layer $\ell \le L-1$.

**Correction (derived on this page, not stated by the source).** The fixed-point equations constrain only the hidden layers, so at a fixed point where the beliefs equal the forward pass the output update $d\theta_L = -\partial \mathcal L/\partial \theta_L$ need not vanish. The source instead states the stronger claim that strict predictive coding agrees with backpropagation only at critical points of the loss, so that all updates are zero. That claim is false: with $L = 2$, $f_1(x) = ax$, $f_2(v) = bv$, $a = x = y = 1$ and $b = 0$, the forward pass is a strict fixed point, both rules give $(da, db) = (0, 1)$, and $\partial\mathcal L/\partial b = -1$.

## Expansion

Setting $dv_\ell = 0$ gives the backward recursion $\epsilon^*_\ell = \epsilon^*_{\ell+1} J_{\ell+1}$, where $J_{\ell+1}$ is the Jacobian of $f_{\ell+1}$. In strict predictive coding the Jacobians are evaluated at relaxed beliefs that are not a forward pass, so the same recursion produces a different product than the backward pass. The free energy $F$ is the negative log joint density of the Gaussian model up to constants, i.e. the variational free energy used in predictive coding accounts of cortex. The argument is a derivation for arbitrary differentiable layer maps. The source also shows numerically that strict predictive coding still learns on MNIST although its updates do not match the gradients (it failed to converge on the 6-layer CIFAR-10 model), and that strict updates with a step of $0.5$ or $1$ diverge.

## Sources

- R. Rosenbaum, "On the relationship between predictive coding and backpropagation", PLoS ONE 17(3) (2022) e0266102, section on strict predictive coding, Eqs (7)–(11) and the paragraph after Eq (11), <https://doi.org/10.1371/journal.pone.0266102>, PMCID PMC8970408.
