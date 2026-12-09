# Univariate time-rescaling theorem

This page is about a single spike train modelled as a point process on a finite observation interval. It asks what law the spike times have once each one is rescaled by the integral of the conditional intensity up to that spike.

Let $N(t)$ be a point process on $[0,T]$, the number of spikes up to time $t$, with spike times $0 \le s_1 < \dots < s_{N(T)} \le T$, history $H_t = \{0 \le s_1 < \dots < s_{N(t)} \le t\}$ (the spike times up to time $t$), and conditional intensity

$$\lambda(t\mid H_t) = \lim_{\Delta\to 0}\frac{\Pr(N(t+\Delta)-N(t) = 1 \mid H_t)}{\Delta}.$$

Write $u_0 = 0$.

**Theorem.** Let $N(t)$, $s_1,\dots,s_{N(T)}$ and $\lambda(t\mid H_t)$ be as above, and let $j = 1,\dots,N(T)$. Then $u_j = \int_0^{s_j}\lambda(t\mid H_t)\,dt$ are the event times of a homogeneous Poisson process of unit rate (time-rescaling theorem); equivalently the rescaled intervals $u_j - u_{j-1}$ are i.i.d. exponential with mean $1$.

## Sources

- L. Tao, K. E. Weber, K. Arai, U. T. Eden, "A common goodness-of-fit framework for neural population models using marked point process time-rescaling", Journal of Computational Neuroscience (2018), Section 2.1, Theorem 1 (Eqs. (1)–(2)), <https://doi.org/10.1007/s10827-018-0698-4>, PMCID PMC6208891.
