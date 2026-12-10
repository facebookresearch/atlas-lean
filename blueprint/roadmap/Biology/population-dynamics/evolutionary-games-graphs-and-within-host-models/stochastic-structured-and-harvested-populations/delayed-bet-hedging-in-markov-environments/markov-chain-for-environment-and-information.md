# Markov chain for environment and information

This page concerns two fluctuating environments and a population whose information about the current environment lags behind it by random response delays. It asks when the pair formed by the environment and that information can be described by a finite Markov chain.

**Setting.** Let $n = 2$. The environment $\epsilon(t)$ is a continuous-time Markov chain on $\{1,2\}$ with generator $\Pi = [\pi_{ij}]$, so it leaves environment $1$ at rate $\pi_{12}$ and environment $2$ at rate $\pi_{21}$. The population's information $\sigma$ catches up with $\epsilon$ after a random response delay $T_{ij}$ that restarts if the environment changes first. Precisely, when the environment changes from $i$ to $j$ at a time $t_0$ with $\sigma(t_0) = i$, a number $T_{ij}$ is drawn independently. If $\epsilon$ stays $j$ until $t_0 + T_{ij}$, then $\sigma$ becomes $j$ at that time. If $\epsilon$ changes before then, $T_{ij}$ is discarded and the procedure starts again. Initially $\sigma(0) = \epsilon(0)$.

**Coxian distributions.** For $\alpha \in \mathbb R_+^{s-1}$ and $\beta \in \mathbb R_+^s$, the Coxian distribution $C(\alpha,\beta)$ is the law of the time of absorption into state $s+1$, starting from state $1$, of the Markov chain on $\{1,\ldots,s+1\}$ that jumps from state $k$ to $k+1$ at rate $\alpha_k$ ($k \le s-1$) and from state $k$ to $s+1$ at rate $\beta_k$ ($k \le s$). **Assumption 4.1:** there are $\alpha,\gamma \in \mathbb R_+^{s-1}$ and $\beta,\delta \in \mathbb R_+^s$ such that $T_{12}$ follows $C(\alpha,\beta)$ and $T_{21}$ follows $C(\gamma,\delta)$.

**The chain $\theta$.** $\theta$ is the time-homogeneous Markov chain on the state space $S = \{(1,1_0),(2,1_1),\ldots,(2,1_s),(2,2_0),(1,2_1),\ldots,(1,2_s)\}$ with $\theta(0) = (\epsilon(0),\epsilon(0)_0)$. In state $(i,j_k)$, $i$ is the environment, $j$ the information and, for $k \ge 1$, $k$ the current phase of the running response delay. Its jumps are:

- from $(1,1_0)$ to $(2,1_1)$ at rate $\pi_{12}$;
- from $(2,1_k)$ to $(1,1_0)$ at rate $\pi_{21}$, to $(2,1_{k+1})$ at rate $\alpha_k$ ($k < s$), and to $(2,2_0)$ at rate $\beta_k$;
- from $(2,2_0)$ to $(1,2_1)$ at rate $\pi_{21}$;
- from $(1,2_k)$ to $(2,2_0)$ at rate $\pi_{12}$, to $(1,2_{k+1})$ at rate $\gamma_k$ ($k < s$), and to $(1,1_0)$ at rate $\delta_k$.

$\Xi$ is the $(2s+2)\times(2s+2)$ generator of $\theta$. Its off-diagonal entries are these rates, and each diagonal entry is minus the sum of the other entries of its row. The map $f\colon S \to \{1,2\}\times\{1,2\}$ is $f(i,j_k) = (i,j)$.

**Proposition.** Under Assumption 4.1, with response delays $T_{12}$ and $T_{21}$ of Coxian (phase-type) distributions with $s$ phases, $(\epsilon,\sigma)$ is a function of a finite Markov chain $\theta$ with $2s+2$ states and generator $\Xi$: namely, $f(\theta) = (\epsilon,\sigma)$.

## Expansion

Phase-type delays make the pair (environment, information) Markov on an enlarged state space.

## Sources

- Masaki Ogura, Masashi Wakaiki and Victor M. Preciado, "Dynamic analysis of bet-hedging strategies as a protection mechanism against environmental fluctuations", arXiv:1603.04682 (2016), Proposition 4.2, <https://doi.org/10.48550/arXiv.1603.04682>. Published version: 2016 IEEE 55th Conference on Decision and Control (CDC) (2016) 4178–4183, <https://doi.org/10.1109/CDC.2016.7798903>.
