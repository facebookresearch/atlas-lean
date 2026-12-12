# Stein variational gradient descent as a gradient flow: mean-field limit

As the number of particles grows, Stein variational gradient descent converges at each fixed iteration to a deterministic measure iteration, and along sufficiently regular solutions of the formal small-step equation the Kullback-Leibler divergence decreases at the rate of the squared Stein discrepancy.

**Theorem (Liu).** Let $p$ be a positive differentiable density on $\mathbb{R}^d$, $k$ a positive definite kernel, and for a probability measure $\mu$ let

$$
\phi^*_{\mu,p}(\cdot)=E_{x\sim\mu}\bigl[\nabla\log p(x)k(x,\cdot)+\nabla_xk(x,\cdot)\bigr],\qquad\Phi_p(\mu)=(\mathrm{id}+\epsilon\,\phi^*_{\mu,p})_\#\mu,
$$

the one-step SVGD map with step $\epsilon$. Assume $g(x,y)=\nabla\log p(x)k(x,y)+\nabla_xk(x,y)$ is bounded and Lipschitz jointly in $(x,y)$, with bounded-Lipschitz norm $\|g\|_{BL}$. Then:

1. $\mathrm{BL}(\Phi_p(\mu),\Phi_p(\mu'))\le(1+2\|\epsilon g\|_{BL})\,\mathrm{BL}(\mu,\mu')$ for all probability measures $\mu,\mu'$, where $\mathrm{BL}$ is the bounded-Lipschitz metric (the source absorbs $\epsilon$ into the kernel);
2. consequently, if the initial empirical measures $\hat\mu^n_0$ of $n$ particles satisfy $\mathrm{BL}(\hat\mu^n_0,\mu^\infty_0)\to0$, then $\mathrm{BL}(\hat\mu^n_\ell,\mu^\infty_\ell)\to0$ for every fixed iteration $\ell$, where $\mu^\infty_{\ell+1}=\Phi_p(\mu^\infty_\ell)$.

Separately, consider the continuous-time equation $\partial_tq_t=-\nabla\cdot(\phi^*_{\mu_t,p}q_t)$, obtained formally from the iteration with time $t=\ell\epsilon$ as $\epsilon\to0$. For solutions with differentiable densities $q_t$ and $\mathrm{KL}(\mu_0\|p)<\infty$ that are regular enough to justify differentiating $\mathrm{KL}(\mu_t\|p)$ under the integral and integrating by parts (the setting of Liu's Theorem 3.4), $\frac{d}{dt}\mathrm{KL}(\mu_t\|p)=-\|\phi^*_{\mu_t,p}\|^2_{\mathcal{H}^d}$, the squared kernel Stein discrepancy.

Weak convergence of the initial empirical measures is not enough without the bounded-Lipschitz hypothesis on $g$: with $k\equiv1$ and a Gaussian target (score $-x$, unbounded), $n-1$ particles at $0$ and one at $n$ converge weakly to $\delta_0$, but the empirical mean is $1$ and one SVGD step moves every particle by $-\epsilon$, whereas $\delta_0$ is fixed. The dissipation identity needs absolutely continuous laws with finite relative entropy.

## Expansion

Prove Lipschitz continuity of $\mu\mapsto\Phi_p(\mu)$ in the bounded-Lipschitz distance from the bounded-Lipschitz norm of $g$: for $f$ with $\|f\|_{BL}\le1$, compare $\int f(x+\epsilon\phi^*_{\mu,p}(x))\,d\mu$ and the same expression for $\mu'$, using that $\phi^*_{\mu,p}-\phi^*_{\mu',p}$ is bounded by $\|g\|_{BL}\,\mathrm{BL}(\mu,\mu')$. Propagate the initial error through $\ell$ iterations. For the continuous-time equation, compute $\frac{d}{dt}\mathrm{KL}(\mu_t\|p)=\int(\log q_t-\log p)\,\partial_tq_t$ and integrate by parts to obtain $-E_{\mu_t}[\nabla\log p\cdot\phi^*+\nabla\cdot\phi^*]$ with $\phi^*=\phi^*_{\mu_t,p}$, which equals $-\|\phi^*\|^2_{\mathcal{H}^d}$ by the reproducing property; the regularity assumed for the solution is what justifies these steps.

## Depends on

- [Stein variational gradient descent is steepest descent of KL in an RKHS](svgd-steepest-descent-of-kl-in-rkhs.md)

## Proof depends on

- [Stein variational gradient descent is steepest descent of KL in an RKHS](svgd-steepest-descent-of-kl-in-rkhs.md)
- [Wasserstein distance of order $p$](../../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)

## Sources

- Q. Liu, *Stein variational gradient descent as gradient flow*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Sections 3–4, [https://proceedings.neurips.cc/paper_files/paper/2017/hash/17ed8abedc255908be746d245e50263a-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2017/hash/17ed8abedc255908be746d245e50263a-Abstract.html).
