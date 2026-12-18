# Short-time KL regularization by overdamped Langevin diffusion

Let $d\ge 1$ be an integer and let $p,q$ be probability laws on $\mathbb R^d$ with finite second moments. Suppose $q$ has a positive density $e^{-U}$, where $U$ is twice continuously differentiable and $\nabla U$ is globally $L$-Lipschitz in Euclidean norm for $L\ge 1$. Let $p_\tau$ be the law at time $\tau$ of $dX_t=-\nabla U(X_t)\,dt+\sqrt{2}\,dB_t$, where $B_t$ is standard $d$-dimensional Brownian motion independent of $X_0\sim p$. There are universal constants $c,C>0$ such that for $0<\tau\le c/L$,

$$
\operatorname{KL}(p_\tau\|q)\le \frac{C}{\tau}W_2(p,q)^2.
$$

Here $W_2$ is the infimum of the root mean square Euclidean distance over couplings, and $\operatorname{KL}(\mu\|\nu)$ is $\int\log(d\mu/d\nu)\,d\mu$ if $\mu$ is absolutely continuous with respect to $\nu$, and $+\infty$ otherwise. Convexity of $U$ is not assumed.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Chen, S. Chewi, H. Lee, Y. Li, J. Lu, and A. Salim, The probability flow ODE is provably fast, Advances in Neural Information Processing Systems 36 (NeurIPS 2023), §D.1, KL bound in the proof of Lemma 6, p. 18. https://proceedings.neurips.cc/paper_files/paper/2023/file/d84a27ff694345aacc21c72097a69ea2-Paper-Conference.pdf
