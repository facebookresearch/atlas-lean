# Conditional Ewens-Pitman predictive formula

This page concerns the Ewens-Pitman model of exchangeable random partitions, which is the two-parameter Chinese restaurant process. It asks for the law of the unlabelled partition of a further sample, given the unlabelled partition of the first sample.

**Setting.** Let $\nabla_\infty=\{x_1\ge x_2\ge\dots\ge0,\ \sum_i x_i\le1\}$ be the ranked infinite simplex and $\mathrm{PD}=\mathrm{PD}(\sigma,\theta)$ the two-parameter Poisson-Dirichlet law on it ($0\le\sigma<1$, $\theta>-\sigma$). This is the law of the decreasing rearrangement of $W_1=V_1$, $W_i=V_i\prod_{j<i}(1-V_j)$ ($i\ge2$), with independent $V_i\sim\mathrm{Beta}(1-\sigma,\theta+i\sigma)$. Write $\mathcal P_n$ for the unlabelled partitions of $n$. A partition $\omega=(\omega_1,\dots,\omega_\ell)\in\mathcal P_n$ has $\ell$ blocks and $|\omega|=n$. Given $x\in\nabla_\infty$, $P(\omega\mid x)=C(\omega)\sum_{i_1,\dots,i_\ell\ \text{distinct}}x_{i_1}^{\omega_1}\cdots x_{i_\ell}^{\omega_\ell}$ is the probability of block-size pattern $\omega$ for a sample drawn exchangeably from $x$ (paintbox sampling), where $C(\omega)$ is the number of set partitions of $\{1,\dots,n\}$ with block sizes $\omega$. Integrating against $\mathrm{PD}$ gives the Ewens-Pitman sampling formula

$$\mathrm{psf}(\omega)=\int P(\omega\mid x)\,\mathrm{PD}(dx)=C(\omega)\,\frac{\prod_{i=0}^{\ell-1}(\theta+i\sigma)}{\theta_{(n)}}\prod_{i=1}^{\ell}(1-\sigma)_{(\omega_i-1)},$$

with rising factorials $a_{(b)}=a(a+1)\cdots(a+b-1)$ and $a_{(0)}=1$. Let a sequence be drawn exchangeably from $X\sim\mathrm{PD}$, which is the Chinese restaurant process with parameters $(\sigma,\theta)$. Then $\Pi_{1:n}$ is the unlabelled partition of its first $n$ elements and $\Pi_{n+1:n+m}$ that of the next $m$. For partitions $\omega\in\mathcal P_n$, $\gamma\in\mathcal P_m$, $\mathrm{coag}(\omega,\gamma)$ is the set of partitions of $n+m$ obtained by merging blocks of $\omega$ with blocks of $\gamma$. For $\mu\in\mathcal P_{n+m}$, $H(\omega,\gamma\mid\mu)\ge0$ is the conditional probability, given that the paintbox partition of all $n+m$ samples is $\mu$, that the first $n$ form $\omega$ and the last $m$ form $\gamma$. This probability does not depend on the frequencies.

**Proposition.** Let $\omega\in\mathcal P_n$ and $\gamma\in\mathcal P_m$. The conditional predictive law of a further sample is $\Pr(\Pi_{n+1:n+m}=\gamma\mid\Pi_{1:n}=\omega)=\sum_{\mu\in\mathrm{coag}(\omega,\gamma)}H(\omega,\gamma\mid\mu)\,\mathrm{psf}(\mu)/\mathrm{psf}(\omega)$ (Proposition 1).

## Sources

- M. Dalla Pria, M. Ruggiero and D. Spanò, "Exact inference via quasi-conjugacy in two-parameter Poisson–Dirichlet hidden Markov models", Journal of the American Statistical Association (2026), 1–12, <https://doi.org/10.1080/01621459.2026.2676717>. Numbering as in the preprint arXiv:2512.22098v4, <https://arxiv.org/abs/2512.22098v4>: Proposition 1.
