# Score and Hessian bounds along the forward process for compactly supported data

Let $d\ge1$, let $K\subset\mathbb R^d$ be a nonempty compact set with diameter $D$ and radius $R=\max_{y\in K}\|y\|$, and let $q$ be a Borel probability measure with $q(K)=1$. For $t>0$ put $\sigma_t^2=1-e^{-2t}$ and let $q_t$ be the [forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md), the law of $e^{-t}X_0+\sigma_tZ$ with $X_0\sim q$ and $Z\sim\mathcal N(0,I_d)$ independent. For $x\in\mathbb R^d$ let $\pi_{t,x}$ be the probability measure on $K$ with density proportional to $y\mapsto\exp(-\|x-e^{-t}y\|^2/(2\sigma_t^2))$ relative to $q$, with mean $\mu_{t,x}$ and covariance matrix $\Sigma_{t,x}$.

Then $q_t$ has a strictly positive smooth density, also denoted $q_t$, and for all $t>0$ and $x\in\mathbb R^d$:

1. $\nabla\log q_t(x)=-\dfrac{x-e^{-t}\mu_{t,x}}{\sigma_t^2}$, and hence $\|\nabla\log q_t(x)\|\le\dfrac{\|x\|+e^{-t}R}{\sigma_t^2}$;
2. $\nabla^2\log q_t(x)=-\dfrac1{\sigma_t^2}I_d+\dfrac{e^{-2t}}{\sigma_t^4}\,\Sigma_{t,x}$, where $0\preceq\Sigma_{t,x}\preceq\dfrac{D^2}4I_d$; hence $\nabla\log q_t$ is Lipschitz on $\mathbb R^d$ with constant $\dfrac1{\sigma_t^2}+\dfrac{e^{-2t}D^2}{4\sigma_t^4}$.

For $0<t\le1$ one has $\sigma_t^2\ge(1-e^{-2})\,t$, so these bounds are of order $(\|x\|+R)/t$ and $1/t+D^2/t^2$ as $t\downarrow0$.

## Depends on

- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)

## Proof depends on

- [Multivariate Tweedie formula for general priors](../score-matching-and-tweedie/multivariate-tweedie-score-denoiser-identity.md)
- [Popoviciu's inequality for random variables](../../../../Analysis/inequalities/kantorovich-bhatia-davis-and-popoviciu-inequalit/popoviciu-inequality-for-random-variables.md)

## Expansion

Find the locators of the corresponding bounds in De Bortoli's paper and compare the constants. The listed prerequisites and differentiation under the integral sign suffice for the proof.

## Sources

- V. De Bortoli, *Convergence of denoising diffusion models under the manifold hypothesis*, Transactions on Machine Learning Research (2022), Section 3, <https://openreview.net/forum?id=MhK5aXo3gB> (not read; unverified), for the question of the behaviour of the score near time zero.
- The identities and bounds in this form are derived here.
