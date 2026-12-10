# Two-size Wright-Fisher variant diffusion limit

This page concerns a variant of the two-size Wright-Fisher model. In the variant, each generation ends with the last offspring whose cost still fits in the resource budget, so the budget is never exceeded. The page asks which process the proportion of small individuals approaches when the budget grows and time is sped up by the same factor.

**Setting.** A haploid population has type-0 (small) and type-1 (large) individuals. Each generation has a resource budget $R>0$; placing a type-0 offspring in the next generation costs $\vartheta\in(0,1)$ units and a type-1 offspring costs $1$. If the current proportion of type 0 is $x$, offspring are created one at a time, each independently of type $0$ with probability $\rho_R(x)$ and of type 1 otherwise (for example $\rho_R(x)=s_R(x)(1-\beta_{1,R})+(1-s_R(x))\beta_{0,R}$ with frequency-dependent selection $s_R$ and parent-independent mutation probabilities $\beta_{i,R}$). In the variant, reproduction stops at the last offspring that still fits in the budget, so the accumulated cost never exceeds $R$, and the next generation consists of the offspring placed so far. Let $X^R_n$ be the proportion of type 0 in generation $n$ of the variant.

**Theorem.** Let $\rho:[0,1]\to\mathbb R$ be Lipschitz continuous, and suppose $X^R_0\to x_0\in[0,1]$ in probability and $R(\rho_R(x)-x)\to\rho(x)$ uniformly in $x\in[0,1]$ as $R\to\infty$. In the variant in which reproduction stops at the last offspring that still fits in the budget (so the cost never exceeds $R$), the same scaling gives the limit $dX_t=\rho(X_t)\,dt+\sqrt{X_t(1-X_t)(1-(1-\vartheta)X_t)}\,dB_t$, without the drift $-(1-\vartheta)X_t(1-X_t)$ that appears in the limit of the original model. That is, $(X^R_{\lfloor Rt\rfloor})_{t\ge0}$ converges in distribution to the solution of this equation with $X_0=x_0$, where $B$ is a standard Brownian motion.

## Proof idea

The sequential sampling is a renewal process. The cost increments are i.i.d., equal to $\vartheta$ with probability $p=\rho_R(x)$ and to $1$ otherwise, with mean $\mu(p)=1-(1-\vartheta)p$. In the original model, the final, stopping step is size-biased towards the larger cost $1$, which produces the drift $-(1-\vartheta)x(1-x)$. In the variant, the overshoot step is discarded, which removes the bias. The variance is still about $p(1-p)\mu(p)/R$, giving the diffusion coefficient $x(1-x)(1-(1-\vartheta)x)$.

## Sources

- G. Alsmeyer, F. Cordero and H. Dopmeyer, "A two-size Wright–Fisher model: asymptotic analysis via uniform renewal theory", Stochastic Processes and their Applications 192 (2026), 104812, <https://doi.org/10.1016/j.spa.2025.104812>. Numbering as in the preprint arXiv:2502.03056v2, <https://arxiv.org/abs/2502.03056v2>: Theorem 2.2.
