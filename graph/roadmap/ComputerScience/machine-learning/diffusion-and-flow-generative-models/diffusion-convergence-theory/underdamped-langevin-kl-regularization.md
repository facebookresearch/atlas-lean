# Short-time KL regularization by underdamped Langevin diffusion

Fix constants $0<a\le b<\infty$. Let $d\ge 1$ be an integer and let $p,q$ be probability laws on $\mathbb R^d$ with finite second moments. Suppose $q$ has a positive density $e^{-U}$, where $U$ is twice continuously differentiable and $\nabla U$ is globally $L$-Lipschitz in Euclidean norm for $L\ge 1$. Let $G$ be the standard Gaussian law on $\mathbb R^d$, and take a friction parameter $\gamma$ with $a\sqrt L\le\gamma\le b\sqrt L$. Start $(Z_0,V_0)$ with the product law $p\otimes G$ and let $\mu_\tau$ be the joint law of position and velocity at time $\tau$ under

$$
dZ_t=V_t\,dt,\qquad dV_t=-(\nabla U(Z_t)+\gamma V_t)\,dt+\sqrt{2\gamma}\,dB_t,
$$

where $B_t$ is standard $d$-dimensional Brownian motion independent of $(Z_0,V_0)$. There are constants $c,C>0$ depending only on $a,b$ such that for $0<\tau\le c/\sqrt L$,

$$
\operatorname{KL}(\mu_\tau\|q\otimes G)\le \frac{C}{\sqrt L\,\tau^3}W_2(p,q)^2.
$$

Here $W_2$ is the infimum of the root mean square Euclidean distance over couplings of the position laws. The relative entropy $\operatorname{KL}(\mu\|\nu)$ is $\int\log(d\mu/d\nu)\,d\mu$ if $\mu$ is absolutely continuous with respect to $\nu$, and $+\infty$ otherwise. Convexity of $U$ is not assumed.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Chen, S. Chewi, H. Lee, Y. Li, J. Lu, and A. Salim, The probability flow ODE is provably fast, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), §D.2, KL bound in the proof of Lemma 9, p. 20. https://proceedings.neurips.cc/paper_files/paper/2023/file/d84a27ff694345aacc21c72097a69ea2-Paper-Conference.pdf
