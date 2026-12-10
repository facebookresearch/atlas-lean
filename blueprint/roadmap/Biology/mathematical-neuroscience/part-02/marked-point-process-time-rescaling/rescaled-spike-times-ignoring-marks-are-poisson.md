# Rescaled spike times ignoring marks are Poisson

This page is about the spikes of a marked point process after each one has been rescaled in time at its own mark. The intensity is assumed not to depend on the process's own past. The question is what process the rescaled times form once the marks are discarded.

Let $N(t)$ be the number of spikes up to time $t$, with spike times $0 \le s_1 < \dots < s_{N(T)} \le T$ in $[0,T]$. Let spikes $(s_j, m_j)$ carry marks in a space $\mathcal{M}$ (discrete or continuous, scalar, vector or functional). Let $H_t$ be the history of spiking activity up to time $t$, including all the marks. The joint mark intensity $\lambda(t,m\mid H_t)$ is defined by

$$\int_{M}\lambda(t,m\mid H_t)\,dm = \lim_{\Delta\to0}\frac{\Pr(\text{a spike with mark in } M \text{ in } (t,t+\Delta] \mid H_t)}{\Delta}, \qquad M \subseteq \mathcal{M}.$$

Define the mark-dependent rescaled times and boundary

$$\tau_j(m) = \int_0^{s_j}\lambda(t,m\mid H_t)\,dt, \qquad b(m) = \int_0^T \lambda(t,m\mid H_t)\,dt,$$

and the region $R = \{(\tau,m) : 0 \le \tau \le b(m)\}$. The indicator $\mathbf 1\{(\tau,m)\in R\}$ equals $1$ when $(\tau,m)$ lies in $R$ and $0$ otherwise.

**Proposition.** Assume that the joint mark intensity $\lambda(t,m)$ does not depend on the process's own past (it is deterministic, or driven only by covariates independent of the spikes and conditioned on), and consider the rescaled times $\tau_j(m_j)$, $j = 1,\dots,N(T)$, of the observed spikes. Ignoring marks, the rescaled times form an inhomogeneous Poisson process with intensity $\tilde\lambda(\tau) = \int_{\mathcal M}\mathbf 1\{(\tau,m)\in R\}\,dm$.

## Sources

- L. Tao, K. E. Weber, K. Arai, U. T. Eden, "A common goodness-of-fit framework for neural population models using marked point process time-rescaling", Journal of Computational Neuroscience (2018), Section 2.2, Corollary 1 (Eqs. (11)–(12)), <https://doi.org/10.1007/s10827-018-0698-4>, PMCID PMC6208891.
