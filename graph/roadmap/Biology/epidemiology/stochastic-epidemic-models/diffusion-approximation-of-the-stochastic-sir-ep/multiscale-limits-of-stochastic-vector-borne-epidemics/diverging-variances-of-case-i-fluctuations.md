# Diverging variances of Case I fluctuations

This page concerns the long-time behaviour of the Case I diffusion limit of a stochastic host–vector SIS epidemic whose vector population size is random, when the fluid limit sits at its endemic equilibrium. It asks whether the variances of the limiting fluctuations stay bounded as time grows.

**Setting.** A host–vector SIS epidemic has $n$ hosts and about $C_0n$ vectors ($C_0>0$ a constant), and the vector population size is random. In Case I, hosts and vectors evolve on the same time scale. The limiting rates are $\beta_h$ (infection of susceptible hosts by infected vectors), $\gamma_h$ (host recovery), $\beta_v$ (infection of susceptible vectors by infected hosts) and $\gamma_v$ (common vector birth and death rate), all positive. The fluid limit $(i_h,C_0-i_v,i_v)$ of the fractions of infected hosts, susceptible vectors and infected vectors solves $\dot i_h=\beta_hi_v(1-i_h)-\gamma_hi_h$ and $\dot i_v=\beta_vi_h(C_0-i_v)-\gamma_vi_v$.

**Limiting fluctuations.** The limiting fluctuations $(\hat I_h,\hat S_v,\hat I_v)$ are the limit in distribution of $\sqrt n$ times the deviations of these three fractions from the fluid limit. They solve a three-dimensional linear SDE driven by Brownian motions. The scaled vector population size is $\hat S_v+\hat I_v$.

**Threshold and equilibrium.** The basic reproduction number is $\mathcal R_0=\sqrt{\dfrac{\beta_h}{\gamma_v}\cdot\dfrac{C_0\beta_v}{\gamma_h}}$. The endemic equilibrium of the fluid limit is $E^e=(i_h^\ast,i_v^\ast)$, with $i_h^\ast=\frac{C_0\beta_h\beta_v-\gamma_h\gamma_v}{C_0\beta_h\beta_v+\beta_v\gamma_h}$ and $i_v^\ast=\frac{C_0\beta_h\beta_v-\gamma_h\gamma_v}{\beta_h(\beta_v+\gamma_v)}$.

**Lemma.** In Case I with $\mathcal R_0>1$ and the fluid limit started (hence staying) at its endemic equilibrium $E^e$, the variances of $\hat I_h(t)$, $\hat S_v(t)$ and $\hat I_v(t)$ tend to $\infty$ as $t\to\infty$.

## Depends on

- [Next-generation basic reproduction number](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)
- [Case I fluid limit of the host–vector SIS](case-i-fluid-limit-of-the-host-vector-sis.md)
- [Threshold stability of the Case I fluid limit](threshold-stability-of-the-case-i-fluid-limit.md)
- [Case I diffusion limit of the host–vector SIS](case-i-diffusion-limit-of-the-host-vector-sis.md)

## Proof depends on

- [Case I diffusion limit of the host–vector SIS](case-i-diffusion-limit-of-the-host-vector-sis.md)

## Remarks

The source's claims beyond the statement above. $\hat S_v+\hat I_v$ is normal with mean $0$ and variance $2\gamma_vC_0t$ (Remark 3.8 (iii)).

## Sources

- Xin Liu, Anuj Mubayi, Dominik Reinhold, Liu Zhu, "Approximation Methods for Analyzing Multiscale Stochastic Vector-borne Epidemic Models", arXiv:1806.03778: Section 2 (model, scalings, $\mathcal R_0$), Remark 3.8 (iii), Lemma 4.2. <https://doi.org/10.48550/arXiv.1806.03778> Published version: Mathematical Biosciences 309 (2019) 42–65, <https://doi.org/10.1016/j.mbs.2019.01.003>.
