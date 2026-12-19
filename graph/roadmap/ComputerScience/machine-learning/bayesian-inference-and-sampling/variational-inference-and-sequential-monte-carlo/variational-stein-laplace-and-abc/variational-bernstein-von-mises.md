# Wang-Blei variational Bernstein-von Mises theorem

When the profiled evidence lower bound differs from the reverse Kullback-Leibler objective of the variational-likelihood posterior by a vanishing amount, as it does without local latent variables, the Gaussian mean-field variational posterior converges in total variation to the product Gaussian closest in Kullback-Leibler divergence to the Bernstein-von Mises limit.

**Theorem (Wang–Blei).** Let $x=x_{1:n}$ be generated from $P_{\theta_0}$ with density $\int p(x,z\mid\theta_0)dz$, where $z=z_{1:n}$ are local latent variables (possibly absent) and $\theta\in\Theta=\mathbb{R}^d$ is the global parameter, with prior density $p(\theta)$. Let $\mathcal{Q}^n$ be a family of densities for $z$ and $\mathcal{Q}^d$ the Gaussian mean-field family of products of univariate normal densities for $\theta$. Define the variational log-likelihood and its posterior

$$
M_n(\theta;x)=\sup_{q(z)\in\mathcal{Q}^n}\int q(z)\log\frac{p(x,z\mid\theta)}{q(z)}dz,\qquad\pi^*(\theta\mid x)=\frac{p(\theta)e^{M_n(\theta;x)}}{c_n(x)},\quad c_n(x)=\int p\,e^{M_n},
$$

the profiled evidence lower bound $\mathcal{L}_n(q)=\sup_{q(z)\in\mathcal{Q}^n}E_{q(\theta)q(z)}\bigl[\log p(\theta)+\log p(x,z\mid\theta)-\log q(\theta)-\log q(z)\bigr]$ for $q\in\mathcal{Q}^d$, and the variational posterior $q^*=\arg\max_{q\in\mathcal{Q}^d}\mathcal{L}_n(q)$. Always $\mathcal{L}_n(q)\le\log c_n(x)-\mathrm{KL}(q\|\pi^*)$. For $m\in\mathbb{R}^d$, $s\in(0,\infty)^d$ and an invertible diagonal $\delta_n$, let $q_{m,s}$ be the law of $\theta_0+\delta_nh$ with $h\sim N(m,\mathrm{diag}(s^2))$. Assume:

1. (prior) $p$ is continuous and positive at $\theta_0$, and $\log p$ is twice differentiable with $\|\nabla^2\log p(\theta)\|\le M_pe^{\|\theta\|^2}$;
2. (testing) for every $\epsilon>0$ there are tests $\phi_n$ with $\int\phi_n\,dP_{\theta_0}\to0$ and $\sup_{\|\theta-\theta_0\|\ge\epsilon}\int(1-\phi_n)e^{M_n(\theta;x)-M_n(\theta_0;x)}dP_{\theta_0}\to0$;
3. (variational LAN) there are random $\Delta_{n,\theta_0}$ bounded in probability, a positive definite $V_{\theta_0}$ and diagonal $\delta_n\to0$ such that for every compact $K\subset\mathbb{R}^d$,

$$
\sup_{h\in K}\Bigl|M_n(\theta_0+\delta_nh;x)-M_n(\theta_0;x)-h^\top V_{\theta_0}\Delta_{n,\theta_0}+\tfrac12h^\top V_{\theta_0}h\Bigr|\to0\quad\text{in }P_{\theta_0}\text{-probability};
$$

4. (rescaled tails) with probability tending to one, $\tilde M_n(h)=M_n(\theta_0+\delta_nh;x)$ is twice differentiable with $\|\nabla_h^2\tilde M_n(h)\|\le C(1+\|h\|)^k$ for all $h$, for constants $C,k$ not depending on $n$;
5. (vanishing local-factor cost) for every compact $K\subset\mathbb{R}^d\times(0,\infty)^d$,

$$
\sup_{(m,s)\in K}\Bigl|\mathcal{L}_n(q_{m,s})-\log c_n(x)+\mathrm{KL}(q_{m,s}\|\pi^*)\Bigr|\to0\quad\text{in }P_{\theta_0}\text{-probability}.
$$

6. (localization at the LAN scale) the ideal posterior is tight in the rescaled coordinates: $\pi^*\bigl(\|\delta_n^{-1}(\theta-\theta_0)\|>M_n\mid x\bigr)\to0$ in $P_{\theta_0}$-probability for every $M_n\to\infty$.

Condition 5 holds with the gap identically zero when there are no local latent variables, and more generally when the conditional density $p(z\mid x,\theta)$ does not depend on $\theta$ and belongs to $\mathcal{Q}^n$. Then $q^*\Rightarrow\delta_{\theta_0}$ in $P_{\theta_0}$-probability, and the law $q^*_{\tilde\theta}$ of $\tilde\theta=\delta_n^{-1}(\theta-\theta_0)$ under $q^*$ satisfies

$$
\bigl\|q^*_{\tilde\theta}-N\bigl(\Delta_{n,\theta_0},\mathrm{diag}(V_{\theta_0})^{-1}\bigr)\bigr\|_{TV}\to0\quad\text{in }P_{\theta_0}\text{-probability},
$$

where $\mathrm{diag}(V_{\theta_0})$ is the diagonal matrix with the diagonal of $V_{\theta_0}$. In particular the variational posterior mean $\hat\theta^*_n$ satisfies $\delta_n^{-1}(\hat\theta^*_n-\theta_0)-\Delta_{n,\theta_0}\to0$ in $P_{\theta_0}$-probability.

Condition 5 cannot be dropped: one global factor is shared by all draws of the local factors, which can cost order one in the rescaled coordinates. With $d=1$, $\theta_0=0$, a standard normal prior, conditionally independent $X_i\mid\theta\sim N(\theta,1)$ and latent $Z_i\mid\theta\sim N(\theta,1)$, and $\mathcal{Q}^n$ all products of univariate normals, $M_n$ is the exact log-likelihood and conditions 1–4 hold with $\delta_n=n^{-1/2}$ and $V_{\theta_0}=1$. But for $q=N(m,s^2)$ the optimal local factors are $N(m,1)$, each costing $s^2/2$, so the gap in condition 5 equals $-ns^2/2$, which is $-\sigma^2/2$ for $s=\sigma/\sqrt n$; the variational variance is $(2n+1)^{-1}$, and the rescaled variance tends to $\tfrac12$ instead of $1$. Without local latent variables $M_n$ is the log-likelihood, $V_{\theta_0}$ is the usual LAN precision and $\pi^*$ is the exact posterior, so the theorem compares the mean-field Gaussian approximation with the true posterior: its marginals are underdispersed, since $(\mathrm{diag}\,V)_{ii}^{-1}\le(V^{-1})_{ii}$. For example, for $x_i$ i.i.d. $N(\theta,\Sigma)$ the hypotheses hold with $\delta_n=n^{-1/2}I_d$ and $V_{\theta_0}=\Sigma^{-1}$. Condition 6 cannot be dropped either: tests against fixed neighbourhoods and LAN on compacts allow a second likelihood peak that stays within every fixed neighbourhood of $\theta_0$ while escaping to infinity in the rescaled coordinates. For example, with no latent variables, $X_i\mid\theta\sim N(b_n(\theta),1)$, $b_n(\theta)=a_ng(\theta/a_n)$, $a_n=n^{-1/4}$ and a smooth $g$ equal to the identity off $[\tfrac12,\tfrac32]$ and to $(u-1)/4$ near $u=1$, conditions 1–5 hold with $V_{\theta_0}=1$, yet the ideal posterior keeps mass of order one near $\theta=a_n$, which violates condition 6, and the Gaussian factor centred there has a larger evidence lower bound than $N(\Delta_n,1)$ in the rescaled coordinates.

## Expansion

Write $h=\delta_n^{-1}(\theta-\theta_0)$ and parametrize the Gaussian product factors by $(m,s)$ in these coordinates. First treat the ideal objective $(m,s)\mapsto-\mathrm{KL}(q_{m,s}\|\pi^*)$. Using the testing and prior conditions, show that $\pi^*$ concentrates on shrinking neighbourhoods of $\theta_0$, and, using condition 6 together with variational LAN on compacts, that the law of $h$ under $\pi^*$ is close in total variation to $N(\Delta_{n,\theta_0},V_{\theta_0}^{-1})$. Total-variation closeness alone does not control reverse-KL minimizers (a normal truncated to $[-n,n]$ converges in total variation to the normal, yet every nondegenerate Gaussian has infinite reverse KL to it), so instead prove, in probability and along subsequences on which $\Delta_{n,\theta_0}$ converges, $\Gamma$-convergence in $(m,s)$ of $\mathrm{KL}(q_{m,s}\|\pi^*)$ to $\mathrm{KL}(q_{m,s}\|N(\Delta_{n,\theta_0},V_{\theta_0}^{-1}))$, using the rescaled polynomial Hessian bound to control the contribution of the tails of $q_{m,s}$, together with equi-coercivity (the objectives tend to infinity as $\|m\|\to\infty$, $s_i\to0$ or $s_i\to\infty$, uniformly with probability tending to one). Equi-coercivity is where condition 6 enters. If $\mathrm{KL}(q\|\pi^*)\le B$, the data-processing inequality applied to the event $A_R=\{\|h\|>R\}$ gives $q(A_R)\le(B+\log2)/\log(1/\pi^*(A_R\mid x))$, so by condition 6 every family of factors with bounded objective is tight in $h$; for Gaussian factors this bounds $\|m\|$ and $\max_is_i$. Conversely, condition 6 and LAN on compacts imply that the density of $h$ under $\pi^*$ is bounded on compacts with probability tending to one, so $s_i\to0$ sends the objective to infinity through the entropy term. Its minimizers therefore converge to the KL projection of $N(\Delta_{n,\theta_0},V_{\theta_0}^{-1})$ onto Gaussian products, which matches means and diagonal precisions. Next transfer to $q^*$: by condition 5, $\mathcal{L}_n-\log c_n$ and $-\mathrm{KL}(\cdot\|\pi^*)$ differ by $o_P(1)$ uniformly on compacts in $(m,s)$, and since $\mathcal{L}_n-\log c_n\le-\mathrm{KL}(\cdot\|\pi^*)$ everywhere, the coercivity of the ideal objective keeps the maximizers of $\mathcal{L}_n$ in a compact set with probability tending to one. Hence $q^*$ has the same limiting parameters, and convergence of Gaussian parameters gives the total-variation statement and the statement about means, which are the parameters $m$.

## Depends on

- [The ELBO is the log evidence minus the KL divergence](../../mean-field-variational-inference/elbo-eq-log-evidence-sub-kl.md)

## Proof depends on

- [The ELBO is the log evidence minus the KL divergence](../../mean-field-variational-inference/elbo-eq-log-evidence-sub-kl.md)
- [The CAVI update maximizes the ELBO over the first factor](../../mean-field-variational-inference/elbo-le-elbo-cavi.md)

## Sources

- Y. Wang and D. M. Blei, *Frequentist consistency of variational Bayes*, Journal of the American Statistical Association 114(527) (2019), 1147–1161, <https://doi.org/10.1080/01621459.2018.1473776>.
