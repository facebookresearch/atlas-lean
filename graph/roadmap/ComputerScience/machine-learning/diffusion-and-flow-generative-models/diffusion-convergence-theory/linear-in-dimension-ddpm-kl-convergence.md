# Linear-in-dimension KL convergence of discretized DDPM

For a data distribution $q$ with identity covariance and no score-Lipschitz assumption, discretized DDPM with a uniform-then-exponentially-shrinking step schedule achieves $\mathrm{KL}(q_\delta \| \hat{p}_{T-\delta}) \le \varepsilon^2$ in $\tilde{O}(d \log^2(1/\delta)/\varepsilon^2)$ steps.

Let $d \ge 1$, let $q \in \mathcal{P}_2(\mathbb{R}^d)$ be a data distribution with finite second moments and $\mathrm{Cov}(q) = I_d$ (Benton et al., Assumption 2; no smoothness, log-concavity, or global score-Lipschitz assumption), let $T \ge 1$, and let $\delta \in (0, 1)$ be an early-stopping time.

Run the exponential-integrator DDPM discretization of the reverse-time OU SDE over $N$ time steps $0 = t_0 < t_1 < \dots < t_N = T - \delta$ using a **uniform-then-exponentially-shrinking** step-size schedule satisfying $\gamma_k = t_{k+1} - t_k \le \kappa \min(1, T - t_{k+1})$ (constant steps for $T - t \ge 1$, then shrinking proportionally to $T - t$ near $T - \delta$) and an approximate score $s$ with weighted $L^2$ error

$$
\sum_{k=0}^{N-1} \gamma_k \, \mathbb{E}_{X \sim q_{T - t_k}}\Bigl[\bigl\|s_{T - t_k}(X) - \nabla \log q_{T - t_k}(X)\bigr\|_2^2\Bigr] \le \varepsilon_{\mathrm{score}}^2.
$$

Then the terminal output distribution $\hat{p}_{T - \delta}$ satisfies (Benton, De Bortoli, Doucet, and Deligiannidis, Theorem 1), up to a universal constant $C > 0$:

$$
\mathrm{KL}\bigl(q_\delta \,\|\, \hat{p}_{T - \delta}\bigr) \le C \bigl( \varepsilon_{\mathrm{score}}^2 + \kappa^2 \, d \, N + \kappa \, d \, T + d \, e^{-2T} \bigr).
$$

By Corollary 1, for $N \ge \log(1/\delta)$ there are times $0 = t_0 < \dots < t_N = T - \delta$ satisfying the step condition with $\kappa = \Theta\bigl((T + \log(1/\delta))/N\bigr)$; taking $T = \tfrac{1}{2} \log(d / \varepsilon_{\mathrm{score}}^2)$ and $N = \Theta\bigl(d (T + \log(1/\delta))^2 / \varepsilon_{\mathrm{score}}^2\bigr)$ gives $\mathrm{KL}(q_\delta \| \hat{p}_{T - \delta}) = O(\varepsilon_{\mathrm{score}}^2)$, so $\tilde{O}(d \log^2(1/\delta) / \varepsilon^2)$ steps approximate $q_\delta$ to within $\varepsilon^2$ in KL divergence — **linear in dimension $d$**.

For a general covariance, Benton et al. (Appendix C, Theorem 2) add a discretization term proportional to $\kappa$ times the second moment of $q$; that version is not stated here.

## Depends on

- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence from any initial law](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process-from-any-initial-law.md)

## Proof depends on

- [Sampling guarantee for score-based diffusion (DDPM)](../sampling-guarantees-for-score-based-diffusion-mo/tv-dist-ddpm-output-le.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)
- [Convergence of the Ornstein–Uhlenbeck process in KL divergence from any initial law](../sampling-guarantees-for-score-based-diffusion-mo/kl-convergence-of-the-ornstein-uhlenbeck-process-from-any-initial-law.md)

## Related topics

- [Girsanov KL error bound for continuous reverse-time diffusion](reverse-ou-kl-bound.md): the continuous-time comparison with a full-horizon reverse SDE and a Lipschitz score field, which this result does not reduce to directly.

## Expansion

- Define the forward process $dX_t=-X_t\,dt+\sqrt2\,dB_t$ with $X_0\sim p_{\mathrm{data}}$ and marginals $q_t$, $\sigma_t^2=1-e^{-2t}$, the reverse process $Y_t=X_{T-t}$ solving $dY_t=\{Y_t+2\nabla\log q_{T-t}(Y_t)\}dt+\sqrt2\,dB_t'$, the approximate process $d\hat Y_t=\{\hat Y_t+2s_\theta(\hat Y_{t_k},T-t_k)\}dt+\sqrt2\,d\hat B_t$ on $[t_k,t_{k+1}]$ with $\hat Y_0\sim\pi_d$, step sizes $\gamma_k=t_{k+1}-t_k$ and marginals $p_t$, and the posterior mean $m_t(x_t)=\mathbb E[X_0\mid X_t=x_t]$ and covariance $\Sigma_t(x_t)=\operatorname{Cov}(X_0\mid X_t=x_t)$ (Benton et al., 2024, Section 1.1, and Appendix F, proof of Proposition 3).
- Define the stochastic localization process $U_s=s\xi+W_s$ with $\xi\sim p_{\mathrm{data}}$, $\mu_s=\operatorname{Law}(\xi\mid U_s)$, $a_s=\mathbb E[\xi\mid U_s]$, $A_s=\operatorname{Cov}(\mu_s)$ and $L_s=d\mu_s/dp_{\mathrm{data}}$ (Benton et al., 2024, Section 1.2).
- Define the path measures $Q$, $P^{\pi_d}$ and $P^{q_T}$ under which $(Y_t)$ solves the reverse equation, the approximate equation started at $\pi_d$, and the approximate equation started at $q_T$, and $E_{s,t}=\mathbb E_Q\|\nabla\log q_{T-t}(Y_t)-\nabla\log q_{T-s}(Y_s)\|^2$ for $0\le s\le t<T$ (Benton et al., 2024, Section 3).
- Prove that $(U_s)_{s>0}$ and $(se^{t(s)}X_{t(s)})_{s>0}$ with $t(s)=\frac12\log(1+s^{-1})$ have the same law (Benton et al., 2024, Appendix A).
- Prove that $A_s(U_s)$ and $\Sigma_t(X_t)$ have the same law when $t=t(s)$ (Benton et al., 2024, Appendix A).
- Prove that $dL_s(x)=L_s(x)(x-a_s)\cdot dW_s'$ for all $s\ge0$ (Benton et al., 2024, Appendix B, proof of Proposition 1).
- Prove that $\frac{d}{ds}\mathbb E[A_s]=-\mathbb E[A_s^2]$ for all $s\ge0$ (Benton et al., 2024, Appendix B, proof of Proposition 2).
- Prove that $\frac{\sigma_t^3}{2\dot\sigma_t}\frac{d}{dt}\mathbb E[\Sigma_t]=\mathbb E[\Sigma_t^2]$ for all $t>0$ (stated without proof in Benton et al., 2024, Section 1.2, Lemma 1).
- Prove that $d(\nabla\log q_{T-t}(Y_t))=-\nabla\log q_{T-t}(Y_t)\,dt+\sqrt2\,\nabla^2\log q_{T-t}(Y_t)\cdot dB_t'$ for $t\in[0,T)$ (Benton et al., 2024, Appendix E, proof of Lemma 3).
- Prove that $\frac{d}{dt}\mathbb E_Q\|e^t\nabla\log q_{T-t}(Y_t)-e^s\nabla\log q_{T-s}(Y_s)\|^2=2e^{2t}\mathbb E_Q\|\nabla^2\log q_{T-t}(Y_t)\|_F^2$ for $0\le s\le t<T$ (Benton et al., 2024, Section 3.1, eq. (8)).
- Prove that $\frac{d}{dt}\mathbb E_Q[\nabla\log q_{T-s}(Y_s)\cdot\nabla\log q_{T-t}(Y_t)]=-\mathbb E_Q[\nabla\log q_{T-s}(Y_s)\cdot\nabla\log q_{T-t}(Y_t)]$ for $0\le s\le t<T$ (Benton et al., 2024, Section 3.1, eq. (9)).
- Prove that $\frac{dE_{s,t}}{dt}=2\mathbb E_Q\|\nabla^2\log q_{T-t}(Y_t)\|_F^2-2E_{s,t}+2\mathbb E_Q[\{\nabla\log q_{T-s}(Y_s)-\nabla\log q_{T-t}(Y_t)\}\cdot\nabla\log q_{T-s}(Y_s)]$ for $0\le s\le t<T$ (Benton et al., 2024, Appendix E, proof of Lemma 4).
- Prove that $\frac{dE_{s,t}}{dt}\le\mathbb E_Q\|\nabla\log q_{T-s}(Y_s)\|^2+2\mathbb E_Q\|\nabla^2\log q_{T-t}(Y_t)\|_F^2$ for $0\le s\le t<T$ (Benton et al., 2024, Section 3.1, eq. (11)).
- Prove that $\nabla\log q_t(x_t)=-\sigma_t^{-2}x_t+e^{-t}\sigma_t^{-2}m_t$ for $t>0$ (Benton et al., 2024, Appendix E, proof of Lemma 5).
- Prove that $\nabla^2\log q_t(x_t)=-\sigma_t^{-2}I+e^{-2t}\sigma_t^{-4}\Sigma_t$ for $t>0$ (Benton et al., 2024, Appendix E, proof of Lemma 5).
- Prove that $\mathbb E_Q\|\nabla\log q_{T-s}(Y_s)\|^2\le d\sigma_{T-s}^{-2}$ for $s\in[0,T)$ (Benton et al., 2024, Appendix E, proof of Lemma 6).
- Prove that $\mathbb E_Q\|\nabla^2\log q_{T-t}(Y_t)\|_F^2\le d\sigma_{T-t}^{-4}-\frac12\frac{d}{dr}\bigl(\sigma_{T-r}^{-4}\mathbb E[\operatorname{Tr}(\Sigma_{T-r})]\bigr)\big|_{r=t}$ for $t\in[0,T)$ (Benton et al., 2024, Appendix E, proof of Lemma 6).
- Prove that, with $E^{(1)}_{s,t}=d\sigma_{T-s}^{-2}+2d\sigma_{T-t}^{-4}$, an index $M$ with $t_M=T-1$ and $\gamma_k\le\kappa\min\{1,T-t_{k+1}\}$ for all $k$, $\sum_{k=0}^{M-1}\int_{t_k}^{t_{k+1}}\int_{t_k}^tE^{(1)}_{t_k,s}\,ds\,dt\lesssim\kappa dT$ (Benton et al., 2024, Appendix E, proof of Lemma 7).
- Prove that, under the same step condition, $\sum_{k=M}^{N-1}\int_{t_k}^{t_{k+1}}\int_{t_k}^tE^{(1)}_{t_k,s}\,ds\,dt\lesssim\kappa^2dN$ (Benton et al., 2024, Appendix E, proof of Lemma 7).
- Prove that, with $E^{(2)}_{s,t}=-\frac{d}{dr}\bigl(\sigma_{T-r}^{-4}\mathbb E[\operatorname{Tr}(\Sigma_{T-r})]\bigr)\big|_{r=t}$ and the same step condition, $\sum_{k=0}^{N-1}\int_{t_k}^{t_{k+1}}\int_{t_k}^tE^{(2)}_{t_k,s}\,ds\,dt\lesssim\kappa d+\kappa^2dN$ (Benton et al., 2024, Appendix E, proof of Lemma 7).
- Prove that, under the same step condition, $\sum_{k=0}^{N-1}\int_{t_k}^{t_{k+1}}\mathbb E_Q\|\nabla\log q_{T-t}(Y_t)-\nabla\log q_{T-t_k}(Y_{t_k})\|^2\,dt\lesssim\kappa^2dN+\kappa dT$ (Benton et al., 2024, Section 3.1, Lemma 2).
- Prove that if $(B_t)_{t\in[0,T]}$ is a $Q$-Brownian motion and $(b_t)_{t\in[0,T]}$ is adapted with $\mathbb E_Q\int_0^T\|b_s\|^2ds<\infty$, $L_t=\int_0^tb_s\,dB_s$ and $\mathbb E_Q[\mathcal E(L)_T]=1$, then $B_t-\int_0^tb_s\,ds$ is a Brownian motion under $\mathcal E(L)_TQ$ (used without proof in Benton et al., 2024, Appendix F, Proposition 6, citing Le Gall, 2016, Theorems 4.13 and 5.22).
- Prove that if $\sum_{k=0}^{N-1}\int_{t_k}^{t_{k+1}}\mathbb E_Q\|\nabla\log q_{T-t}(Y_t)-s_\theta(Y_{t_k},T-t_k)\|^2dt<\infty$, then $\mathrm{KL}(Q\|P^{q_T})$ is at most that sum (Benton et al., 2024, Appendix F, proof of Proposition 3).
- Prove that $\mathrm{KL}(Q\|P^{q_T})\lesssim\varepsilon_{\mathrm{score}}^2+\kappa^2dN+\kappa dT$ (Benton et al., 2024, Section 3.2, Lemma 8).
- Prove that $\mathrm{KL}(Q\|P^{\pi_d})=\mathrm{KL}(Q\|P^{q_T})+\mathrm{KL}(q_T\|\pi_d)$ (Benton et al., 2024, Section 3.3, eq. (17)).
- Prove that $\mathrm{KL}(q_T\|\pi_d)\lesssim(d+\mathbb E\|X_0\|^2)e^{-2T}$ for $T\ge1$, where $X_0\sim p_{\mathrm{data}}$ (stated without proof in Benton et al., 2024, Appendix C, Proposition 5).
- Prove that $\mathrm{KL}(q_\delta\|p_{t_N})\le\mathrm{KL}(Q\|P^{\pi_d})$ (stated without proof in Benton et al., 2024, Section 3.3).

## Sources

- J. Benton, V. De Bortoli, A. Doucet, and G. Deligiannidis, *Nearly $d$-linear convergence bounds for diffusion models via stochastic localization*, Twelfth International Conference on Learning Representations (ICLR 2024), Theorem 1 and Corollary 1. <https://openreview.net/forum?id=r5njV3BsuD>
