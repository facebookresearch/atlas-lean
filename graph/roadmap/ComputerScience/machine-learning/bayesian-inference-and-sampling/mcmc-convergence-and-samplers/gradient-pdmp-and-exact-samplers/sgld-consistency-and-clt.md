# Consistency and central limit theorem for stochastic gradient Langevin dynamics

Stochastic gradient Langevin dynamics with decreasing steps gives weighted ergodic averages that converge almost surely to target expectations and satisfy a central limit theorem with an explicit optimal step-size decay.

**Theorem (Teh–Thiery–Vollmer).** Let $\pi\propto e^{-U}$ on $\mathbb{R}^d$. SGLD uses unbiased gradient estimates $\widehat{\nabla\log\pi}(\theta,U)=\nabla\log\pi(\theta)+H(\theta,U)$ with $E[H(\theta,U)]=0$, where $U_1,U_2,\dots$ are i.i.d. and independent of the Gaussian noise, and iterates $\theta_m=\theta_{m-1}+\tfrac{\delta_m}2\widehat{\nabla\log\pi}(\theta_{m-1},U_m)+\sqrt{\delta_m}\,\eta_m$ with $\eta_m$ i.i.d. $N(0,I_d)$. Let the steps $\delta_m$ be decreasing with $\delta_m\to0$ and $T_m=\sum_{k\le m}\delta_k\to\infty$, and let $\pi_m(\phi)=T_m^{-1}\sum_{k=1}^m\delta_k\phi(\theta_{k-1})$. Assume that $\theta\mapsto\nabla\log\pi(\theta)$ is continuous and that there is a twice differentiable $V:\mathbb{R}^d\to[1,\infty)$ with bounded second derivatives and $V(\theta)\to\infty$ as $\|\theta\|\to\infty$, such that $E\|H(\theta,U)\|^{2p_H}\lesssim V(\theta)^{p_H}$ for some $p_H\ge2$, $\|\nabla V\|^2+\|\nabla\log\pi\|^2\lesssim V$, and $\tfrac12\langle\nabla V,\nabla\log\pi\rangle\le-\alpha V+\beta$ for constants $\alpha,\beta>0$.

1. (Consistency) For $\phi$ with $|\phi|/V^{p}$ bounded for some $p<p_H/2$, $\pi_m(\phi)\to\pi(\phi)$ almost surely.
2. (Fluctuations) Suppose in addition $p_H\ge5$ and that the Poisson equation $\phi-\pi(\phi)=\mathcal{L}h$, $\mathcal{L}h=\tfrac12\langle\nabla\log\pi,\nabla h\rangle+\tfrac12\Delta h$, has a solution with $\|\nabla^nh\|\lesssim V^{p_H}$ for $n\le4$ and bounded fifth derivative. Let $\sigma^2=\pi(\|\nabla h\|^2)$, $B_m=T_m^{-1/2}\sum_{k\le m}\delta_k^2$, and, with $\Theta\sim\pi$, $U$ independent, $G=\widehat{\nabla\log\pi}(\Theta,U)$ and $\eta\sim N(0,I_d)$,

$$
c(\phi)=-E\Bigl[\tfrac18\nabla^2h(\Theta)[G,G]+\tfrac14\nabla^3h(\Theta)[\nabla\log\pi(\Theta),I]+\tfrac1{24}\nabla^4h(\Theta)[E\,\eta^{\otimes4}]\Bigr],
$$

where $\nabla^3h[v,I]=\sum_{i,j}\partial_i\partial_i\partial_jh\,v_j$ and $\nabla^4h[E\eta^{\otimes4}]=3\Delta^2h$. Then:
   - if $B_m\to0$, $\sqrt{T_m}\,(\pi_m(\phi)-\pi(\phi))\Rightarrow N(0,\sigma^2)$;
   - if $B_m\to B_\infty\in(0,\infty)$, $\sqrt{T_m}\,(\pi_m(\phi)-\pi(\phi))\Rightarrow N(B_\infty c(\phi),\sigma^2)$;
   - if $B_m\to\infty$, $\dfrac{T_m}{\sum_{k\le m}\delta_k^2}\,(\pi_m(\phi)-\pi(\phi))\to c(\phi)$ in probability.

For $\delta_m=(m_0+m)^{-a}$ with $a\in(0,1]$ these regimes correspond to $a>1/3$, $a=1/3$ and $a<1/3$.

The averaging weights $\delta_k$ multiply $\phi(\theta_{k-1})$, the state before the $k$-th update. The coefficient $c(\phi)$ collects the order-$\delta^2$ terms of the expected one-step increment of $h$ along SGLD: $\tfrac18\nabla^2h[G,G]$ from the squared drift, $\tfrac14\nabla^3h[\nabla\log\pi,I]$ from the drift–noise cross term, and $\tfrac1{24}\nabla^4h[E\eta^{\otimes4}]$ from the fourth moment of the Gaussian increment.

## Expansion

Apply Itô–Taylor expansion of the Poisson solution $h$ along the SGLD recursion to write $\pi_m(\phi)-\pi(\phi)$ as $T_m^{-1}$ times the sum of a martingale with quadratic variation $\sigma^2T_m(1+o(1))$, a deterministic-order bias term proportional to $\sum_k\delta_k^2\mu(\phi)$, and remainders controlled by the Lyapunov moment bounds. Show moment bounds $\sup_mE\,V^p(\theta_m)<\infty$ from the drift condition and the gradient-noise moments. Conclude consistency from the strong law for martingales and the three regimes from the martingale central limit theorem according to the limit of $B_m$.

## Depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)

## Proof depends on

- [One step of the Langevin Monte Carlo algorithm, on laws](../../langevin-monte-carlo/lmc-step.md)

## Sources

- Y. W. Teh, A. H. Thiery and S. J. Vollmer, *Consistency and fluctuations for stochastic gradient Langevin dynamics*, Journal of Machine Learning Research 17(7) (2016), 1–33, [https://jmlr.org/papers/v17/teh16a.html](https://jmlr.org/papers/v17/teh16a.html).
