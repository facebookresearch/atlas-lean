# Pairwise coalescence time in the spatial Λ-Fleming–Viot process as a Cox process

**Setting.** Consider the Gaussian version of the spatial $\Lambda$-Fleming–Viot process (SLFV) on $\mathbb{R}^2$ with event intensity $\lambda\ge0$ per unit area and time, impact parameter $0\le u_0\le1$ and scale $\theta\ne0$. Backwards in time, reproduction events centred at $z$ arrive at rate $\lambda\,dz$, and each lineage is hit independently, a lineage at $x$ with probability [$p(x,z)=u_0\exp(-\|x-z\|^2/(2\theta^2))$](../spatial-lambda-fleming-viot-pair-coalescence/gaussian-impact.md). If exactly one lineage of a pair is hit, it jumps to a parental location drawn from the [Gaussian density](../spatial-lambda-fleming-viot-pair-coalescence/parental-density.md) $(2\pi\theta^2)^{-1}\exp(-\|z-w\|^2/(2\theta^2))$ of mean $z$ and covariance $\theta^2I$ (exactly Gaussian, as in the source's high-density limit); if both are hit, they coalesce. Integrating $p(x,z)\,p(y,z)$ over $z$, two lineages at squared distance $d$ coalesce at [rate](../spatial-lambda-fleming-viot-pair-coalescence/lam-mul-integral-eq-pair-coalescence-rat.md)

$$\rho^*(d) = \pi\theta^2u_0^2\lambda\,\exp\Big(-\frac{d}{4\theta^2}\Big).$$

Start the pair at $x_0,y_0\in\mathbb{R}^2$, and let $\Pr$ be the laws at times $t\ge0$ of the pair process with these dynamics, given as [transition laws satisfying Dynkin's formula for its generator](../spatial-lambda-fleming-viot-pair-coalescence/is-pair-transition-family.md). Let $T_0$ be the coalescence time, $D_t=\|X_t-Y_t\|^2$ for $t<T_0$ and $D_t=0$ for $t\ge T_0$, $Z_t=D_t/(4\theta^2)$, $\Delta=2\pi\theta^2u_0$,

$$\mathcal{M}_t(s) = \mathbb{E}\big[e^{-sZ_t}\mathbf{1}_{T_0>t}\big]\qquad\text{and}\qquad m_k(t)=\mathbb{E}\big[Z_t^k\mathbf{1}_{T_0>t}\big].$$

Let also $Y=(Y^1,Y^2)$, on some probability space, be a [pair process from $(x_0,y_0)$ that moves by the single-lineage jumps only](../spatial-lambda-fleming-viot-pair-coalescence/is-non-coalescing-pair-process.md), events hitting both lineages being discarded; and let $\mathcal A\subseteq\mathbb{R}^2$ have area $0<|\mathcal A|<\infty$, with $\Pr_{\mathcal A}$ the laws, given in the same way, of the pair process from $x_0,y_0$ when event centres are restricted to $\mathcal A$ (rate $\lambda$ per unit area of $\mathcal A$, parental jumps still Gaussian).

**Theorem.** For every $t\ge0$:

1. *(hazard representation)* $\Pr(T_0 > t) = \exp\big(-\pi\theta^2u_0^2\lambda\int_0^t \mathcal{M}_u(1)/\mathcal{M}_u(0)\,du\big)$, where $\mathcal{M}_u(1)/\mathcal{M}_u(0)=\mathbb{E}[e^{-Z_u}\mid T_0>u]$;
2. $\Pr(T_0 \le t) = 1 - \mathcal{M}_t(0)$;
3. for every $k\ge0$, $\partial_s^k\mathcal{M}_t(0)/\mathcal{M}_t(0) = \mathbb{E}[(-Z_t)^k \mid T_0 > t]$, the derivatives at $s=0$ taken from the right;
4. if $t>0$, then for every $s\ge0$

    $$\partial_t\mathcal{M}_t(s) = 2\Delta\lambda\Big(\frac{\mathcal{M}_t\big(\frac{s}{1+s}\big)}{1+s} - \mathcal{M}_t(s) - \frac{2u_0\,\mathcal{M}_t\big(1+\frac{s}{3s+4}\big)}{3s+4}\Big) + \frac{\Delta\lambda u_0}{2}\,\mathcal{M}_t(1+s);$$

5. if $t>0$, then $m_1'(t) = 2\Delta\lambda\big(\mathcal{M}_t(0) - \tfrac{u_0}{8}\big(3\mathcal{M}_t(1) + \partial_s\mathcal{M}_t(1)\big)\big)$;
6. if $t>0$, then $m_2'(t) = 4\Delta\lambda\big(\mathcal{M}_t(0) + 2m_1(t)\big) - \tfrac{9u_0}{8}\Delta\lambda\,\mathcal{M}_t(1) + \tfrac{u_0}{8}\Delta\lambda\big(6\,\partial_s\mathcal{M}_t(1) + \tfrac72\,\partial_s^2\mathcal{M}_t(1)\big)$;
7. *(Cox description)*

    $$\Pr(T_0 > t) = \mathbb{E}\Big[\exp\Big(-\int_0^t\rho^*\big(\|Y^1_u-Y^2_u\|^2\big)\,du\Big)\Big];$$

8. *(bounded habitat)*

    $$\log\Pr_{\mathcal A}(T_0 > t) = -\int_0^t\lambda|\mathcal A|\,u_0^2\,\mathbb{E}_{\mathcal A}\Big[\exp\Big(-\frac{\|X_u - Z\|^2 + \|Y_u - Z\|^2}{2\theta^2}\Big)\,\Big|\,T_0 > u\Big]\,du,$$

    where $Z$ is uniform on $\mathcal A$ and independent of the pair.

## Remarks

The source's claims beyond the statement above. "We assume $u_0=1$ from here on; the results may be reproduced in the same way for other values of this parameter." (Section 4.) "In any case, if $t$ is large, $\mathcal{M}_{Z_t}(0)$ is close to $p^*$ (Lemma 1*b*), so $c_1/\mathcal{M}_{Z_t}(0)$ and $c_2/\mathcal{M}_{Z_t}(0)$ are almost constant, which shows that $\mu_1(t)$ is asymptotically linear (and $\mu_2(t)$ quadratic)." (Section 5.2, after Eqs. (50)–(51).) "$\log\left(\Pr(T_0> t|x_0,y_0)\right)=-\int_0^{t}\mathbb{E}\left(\lambda u_0^2 \exp\left(-\frac{\|X_u-Z\|^2+\|Y_u-Z\|^2}{2\theta^2}\right)\,\Big|\, T_0>u,x_0,y_0 \right)\mathrm{d}u$ where $Z$ is an event location uniformly distributed on $\mathcal{A}$, and the expectation is taken over $X_u$, $Y_u$ and $Z$." (Section 3.3, Eq. (26), for a rectangle $\mathcal A$; it has $\lambda u_0^2$ where item 8 has $\lambda|\mathcal A|u_0^2$.) "Since the conditional expectation […] is bounded, it has to approach a limiting value $c$, with $1\geq c>0$ as $t \to \infty$. If $t$ is large, we have the following approximation for the density of coalescence times: $\frac{\partial}{\partial t}\Pr(T_0\leq t|x_0,y_0)\propto\exp\left(-\lambda u_0^2ct\right)$" (Section 3.3, Eq. (27).)

## Expansion

The hazard identity follows from $\Pr(T_0 \le t + h \mid T_0 > t) = h\,\mathbb{E}[\rho^*(D_t) \mid T_0 > t] + o(h)$, integrating the resulting ODE for $\log\Pr(T_0 > t)$. Conditioning on the whole path of the non-coalescing motion turns coalescence into a doubly stochastic (Cox) process: given the path, $T_0$ has the random integrated hazard $\int_0^t\rho(u)\,du$, which need not make it a mixture of constant-rate exponential waiting times; the expectation of the exponential replaces the exponential of the expectation in the hazard form. Approximating the conditional law of $Z_t$ by a Gamma distribution matched to its first two moments gives simple, accurate closed-form approximations of the distribution of $T_0$ on the plane, and the analysis bears on whether the SLFV genealogy comes down from infinity. For the ball-shaped events of the disc model the pair coalescence rate is instead an overlap-volume kernel, as for the [two-lineage process with ball-shaped events](slfv-dual-lineage-process-under-the-integrabilit.md).

## Sources

- Johannes Wirtz and Stéphane Guindon, "Rate of coalescence of lineage pairs in the spatial Λ-Fleming–Viot process", *Theoretical Population Biology* 146 (2022), 15–28, <https://doi.org/10.1016/j.tpb.2022.05.002>. Numbering as in the preprint arXiv:2109.05833v1, <https://arxiv.org/abs/2109.05833v1>: Section 2 (SLFV dynamics and coalescence rate), Section 3 (ODE and Cox-process representations, rectangle case) and Sections 4–5 (dynamics of $Z_t$ and approximations).
