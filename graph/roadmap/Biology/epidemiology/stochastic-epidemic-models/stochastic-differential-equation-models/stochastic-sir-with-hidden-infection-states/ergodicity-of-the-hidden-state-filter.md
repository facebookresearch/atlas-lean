# Ergodicity of the hidden-state filter

This page concerns the nonlinear filter that tracks, from noisy observations, the unobserved fraction of infected individuals among those with hidden infection status in stochastic SIR models with hidden states. It asks how this filter behaves in the long run as a process of probability measures.

**Setting.** Let $\alpha(t)\in[0,1]$ be the (unobserved) fraction of hidden-state individuals that are infected, a Markov-Feller signal with unique invariant measure $\mu^*$ whose transition probabilities $P(t,x,\cdot)$ converge in total variation, $\lim_{t\to\infty}\|P(t,x,\cdot)-\mu^*\|_{\mathrm{TV}}=0$ for every $x\in[0,1]$. It is observed only through $dy(t)=g(\alpha(t))\,dt+dW(t)$, $y(0)=0$, with $g:[0,1]\to\mathbb{R}$ continuous, $W$ a standard Brownian motion and $\alpha$ independent of $W$. Let $\mathcal{F}^y_t=\sigma\{y(s):0\le s\le t\}\vee\sigma(\alpha(0))$, and let $\Pi_t(\cdot)=\mathbb{P}[\alpha(t)\in\cdot\mid\mathcal{F}^y_t]$ be the nonlinear (Fujisaki-Kallianpur-Kunita) filter. It takes values in the space $\mathcal{M}$ of probability measures on $[0,1]$ with the weak topology. For $\nu\in\mathcal{M}$ and continuous $l$ on $[0,1]$, write $\nu(l)=\int_0^1 l(x)\,\nu(dx)$. A probability measure $\Phi$ on $\mathcal{M}$ has barycenter $\mu^*$ when $\mu^*(l)=\int_{\mathcal{M}}\nu(l)\,\Phi(d\nu)$ for every continuous $l$ on $[0,1]$.

**Proposition.** The filter $(\Pi_t)$ is a Markov-Feller process on probability measures on $[0,1]$ with a unique invariant measure $\Phi^*$ whose barycenter is $\mu^*$.

## Sources

- Nguyen Du, Alexandru Hening, Nhu Nguyen and George Yin, "Hybrid stochastic epidemic SIR models with hidden states", Nonlinear Analysis: Hybrid Systems 49 (2023), 101368, <https://doi.org/10.1016/j.nahs.2023.101368>; numbering as in the published version: Section 2 (standing assumptions, Assumption 2.2), Section 3, Proposition 3.2.
