# Joint confidence and variance error for UCRL-VTR+

Let $H,K,d$ be positive integers, $B,\lambda>0$ and $0<\delta<1$. Consider $K$ episodes of UCRL-VTR+ in a stage-dependent $B$-bounded linear mixture MDP of horizon $H$ and feature dimension $d$, with countable nonempty states $\mathcal S$, finite nonempty actions $\mathcal A$, and deterministic rewards $r_h(s,a)\in[0,1]$. Write $P_h$ and $\theta_h^\star$ for the transition law and its parameter. In what follows $1\le k\le K$ and $1\le h\le H$ unless otherwise specified. Write $\phi_f(s,a)=\sum_{s'\in\mathcal S}\phi(s'\mid s,a)f(s')$, with pointwise squares, and $\|w\|_M=\sqrt{w^{\mathsf T}Mw}$. For a bounded signed function $f$, interpret the feature sum by subtracting the sums for its positive and negative parts. Define the radii, with $\ell_k=\log(4k^2H/\delta)$, by

$$
\begin{aligned}
\hat\beta_k&=8\sqrt{d\log(1+k/\lambda)\ell_k}+4\sqrt d\,\ell_k+\sqrt\lambda B,\\
\check\beta_k&=8d\sqrt{\log(1+k/\lambda)\ell_k}+4\sqrt d\,\ell_k+\sqrt\lambda B,\\
\tilde\beta_k&=8\sqrt{dH^4\log(1+kH^4/(d\lambda))\ell_k}+4H^2\ell_k+\sqrt\lambda B.
\end{aligned}
$$

For the observed transition $(s_h^j,a_h^j,s_{h+1}^j)$ in episode $j$, put $x_{j,h}=\phi_{V_{j,h+1}}(s_h^j,a_h^j)$, $z_{j,h}=\phi_{V_{j,h+1}^2}(s_h^j,a_h^j)$ and $Y_{j,h}=V_{j,h+1}(s_{h+1}^j)$. The first- and second-moment fits at episode $k$ are

$$
\begin{aligned}
\hat\Sigma_{k,h}&=\lambda I_d+\sum_{j=1}^{k-1}\frac{x_{j,h}x_{j,h}^{\mathsf T}}{\bar\sigma_{j,h}^2}, &
\hat\theta_{k,h}&=\hat\Sigma_{k,h}^{-1}\sum_{j=1}^{k-1}\frac{x_{j,h}Y_{j,h}}{\bar\sigma_{j,h}^2},\\
\tilde\Sigma_{k,h}&=\lambda I_d+\sum_{j=1}^{k-1} z_{j,h}z_{j,h}^{\mathsf T}, &
\tilde\theta_{k,h}&=\tilde\Sigma_{k,h}^{-1}\sum_{j=1}^{k-1}z_{j,h}Y_{j,h}^2.
\end{aligned}
$$

Here $I_d$ is the identity and empty sums are zero. At the start of episode $k$, set $V_{k,H+1}=0$ and compute backwards, capping $Q_{k,h}$ only from above:

$$
\begin{aligned}
Q_{k,h}(s,a)&=\min\{H,\ r_h(s,a)+\langle\hat\theta_{k,h},\phi_{V_{k,h+1}}(s,a)\rangle+\hat\beta_k\|\phi_{V_{k,h+1}}(s,a)\|_{\hat\Sigma_{k,h}^{-1}}\},\\
V_{k,h}(s)&=\max_{a\in\mathcal A}Q_{k,h}(s,a).
\end{aligned}
$$

Choose a maximizing action $a_h^k$ at $s_h^k$ using a fixed tie rule. Conditional on the history through this choice, the next state has law $P_h(\cdot\mid s_h^k,a_h^k)$. Writing $[u]_b=\min\{b,\max\{0,u\}\}$ for $b\ge 0$, set

$$
\begin{aligned}
\bar v_{k,h}&=[\langle z_{k,h},\tilde\theta_{k,h}\rangle]_{H^2}-[\langle x_{k,h},\hat\theta_{k,h}\rangle]_H^2,\\
E_{k,h}&=\min\{H^2,\ 2H\check\beta_k\|x_{k,h}\|_{\hat\Sigma_{k,h}^{-1}}\}+\min\{H^2,\ \tilde\beta_k\|z_{k,h}\|_{\tilde\Sigma_{k,h}^{-1}}\},\\
\bar\sigma_{k,h}^2&=\max\{H^2/d,\ \bar v_{k,h}+E_{k,h}\}.
\end{aligned}
$$

Let $v_{k,h}$ be the variance of $V_{k,h+1}(S')$ under the one-step law $S'\sim P_h(\cdot\mid s_h^k,a_h^k)$, holding the function and the current pair fixed. With probability at least $1-3\delta$ over the trajectories, the following bounds hold on one event for all $k,h$:

$$
\begin{aligned}
\|\hat\theta_{k,h}-\theta_h^\star\|_{\hat\Sigma_{k,h}}&\le\hat\beta_k\le\check\beta_k,\\
\|\tilde\theta_{k,h}-\theta_h^\star\|_{\tilde\Sigma_{k,h}}&\le\tilde\beta_k,\\
|\bar v_{k,h}-v_{k,h}|&\le E_{k,h}.
\end{aligned}
$$

## Depends on

- [Linear mixture MDP](linear-mixture-mdp.md)

## Proof depends on

- [One-step moments in a linear mixture MDP](../linear-mixture-moments.md)
- [Bernstein-type self-normalized bound for vector-valued martingales](bernstein-self-normalized-bound.md)
- [Pointwise error of the UCRL-VTR+ clipped variance estimate](ucrl-vtr-clipped-variance-error.md)

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", Conference on Learning Theory (COLT 2021), PMLR 134:4532–4576, arXiv:2012.08507v2, Section 5.1, Algorithm 2, Lemma 5.2 and equations (5.6)–(5.8); Appendix C.1, equations (C.4)–(C.7).
