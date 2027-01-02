# Ridge updates for pessimistic value iteration in linear MDPs

In the linear MDP of Jin, Yang and Wang, take $K\ge 1$ trajectories in a dataset $\mathcal D$. At stage $h$ of trajectory $\tau$, write $x_h^\tau,a_h^\tau,r_h^\tau,x_{h+1}^\tau$ for the state, action, reward and next state, and $u_h^\tau=\phi(x_h^\tau,a_h^\tau)$ for the feature vector. Fix a ridge parameter $\lambda>0$ and a penalty scale $\beta>0$.

Start with $\widehat V_{H+1}=0$. At each stage $h=H,\ldots,1$ form the responses $y_h^\tau=r_h^\tau+\widehat V_{h+1}(x_{h+1}^\tau)$ and the ridge estimate

$$
\Lambda_h=\lambda I_d+\sum_{\tau=1}^K u_h^\tau(u_h^\tau)^\top,
\qquad \widehat w_h=\Lambda_h^{-1}\sum_{\tau=1}^K u_h^\tau y_h^\tau,
$$

where $I_d$ is the identity matrix. The corresponding ridge objective for $w\in\mathbb R^d$ is $\sum_{\tau=1}^K(y_h^\tau-(u_h^\tau)^\top w)^2+\lambda\|w\|_2^2$. For positive definite $M$ put $\|v\|_M=\sqrt{v^\top Mv}$. Use the following estimated backup and penalty in pessimistic value iteration:

$$
(\widehat{\mathbb B}_h\widehat V_{h+1})(x,a)=\phi(x,a)^\top\widehat w_h,
\qquad \Gamma_h(x,a)=\beta\|\phi(x,a)\|_{\Lambda_h^{-1}}.
$$

At every state $x$, choose an action distribution $\widehat\pi_h(\cdot\mid x)$ maximizing the mean of

$$
\widehat Q_h(x,a)=\max\{0,\min\{\phi(x,a)^\top\widehat w_h-\Gamma_h(x,a),H-h+1\}\}.
$$

Set $\widehat V_h(x)$ to this maximal mean. The output $\mathrm{Pess}(\mathcal D)$ is the policy $(\widehat\pi_h)_{h=1}^H$. The recursion presupposes attained maxima at every state and stage for each dataset. In probabilistic statements the estimates and choices are jointly measurable in their arguments and the data, with the choices giving probability kernels.

## Depends on

- [Linear MDP with an integral bound on the transition measures](linear-mdp-for-offline-learning.md)
- [Pessimistic value iteration](pessimistic-value-iteration.md)
- [Ridge estimate](../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Ridge objective](../../supervised-learning/least-squares-ridge-and-lasso-regression/ridge.md)

## Proof depends on

None.

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, §§2.2, 4.1 and 4.2, Algorithms 1 and 2, (4.5) to (4.7). See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), §4.2, Algorithm 2.
