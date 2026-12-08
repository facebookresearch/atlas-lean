# Propagation of chaos for dynamic-landscape IFM

This page concerns a variant of Hanski's incidence function model (IFM) in which patch characteristics change over time as a Markov chain. It asks how the occupancy of a single patch behaves as the number of patches grows, and how that patch relates to the rest of the metapopulation.

**Model.** A metapopulation has $n$ habitat patches. Patch $i$ has a fixed location $z_i\in\Omega\subset\mathbb R^d$ and a time-varying characteristic $\theta_{i,t}$ in a finite set $\Theta$. The characteristic evolves as a Markov chain with common transition kernel $P$, which is a transition probability matrix $(P_{\theta\eta})$ on $\Theta$. The chains of different patches are independent of each other and of the occupancy process. The pairs $(\theta_{i,0},z_i)$ are i.i.d., the locations have density $\zeta$ on $\Omega$, and $\theta_{i,0}$ is independent of $z_i$. The characteristic determines a local survival probability $s(\theta)\in[0,1]$ and a patch weight $a(\theta)\ge0$. Write $X^n_t=(X^n_{1,t},\dots,X^n_{n,t})\in\{0,1\}^n$ for the occupancy vector at time $t$, where $X^n_{i,t}=1$ if patch $i$ is occupied and $X^n_{i,t}=0$ otherwise. Write $\theta^n_t=(\theta_{1,t},\dots,\theta_{n,t})$ and $z^n=(z_1,\dots,z_n)$. Given the occupancy vector, the characteristics and the locations, the $X^n_{i,t+1}$ are independent with

$$\mathbb P\bigl(X^n_{i,t+1}=1\mid X^n_t,\theta^n_t,z^n\bigr)=s(\theta_{i,t})X^n_{i,t}+f\Bigl(n^{-1}\sum_{j=1}^nX^n_{j,t}D(z_i,z_j)a(\theta_{j,t});\theta_{i,t}\Bigr)\bigl(1-X^n_{i,t}\bigr),$$

where $D(z,\tilde z)=e^{-\alpha\|z-\tilde z\|}$ is the dispersal kernel, with $\alpha>0$ and $\|\cdot\|$ the Euclidean norm on $\mathbb R^d$. The function $f(\cdot;\theta):[0,\infty)\to[0,1]$ is the colonization function. Hanski's incidence function model is the static case.

Assume three things. First, the landscape chain is irreducible, aperiodic and stationary with invariant law $\pi$, a probability distribution $(\pi_\theta)$ on $\Theta$ with $\pi P=\pi$. So $\theta_{i,0}$ has law $\pi$. Second, $\Omega$, the support of the patch locations, is bounded. Third, each $f(\cdot;\theta)$ is Lipschitz continuous.

Let $P^\ast$ be the **dual** transition matrix of $P$ with respect to $\pi$, that is, $\pi_iP_{ij}=\pi_jP^\ast_{ji}$ for all $i,j\in\Theta$. Integrals over the finite set $\Theta$ are sums: $\int_\Theta g(\eta)\,\pi(d\eta)=\sum_{\eta\in\Theta}g(\eta)\pi_\eta$ and $\int_\Theta g(\eta)\,P^\ast(\theta,d\eta)=\sum_{\eta\in\Theta}P^\ast_{\theta\eta}g(\eta)$. A function $h$ on $\Theta\times\Omega$ is continuous when $h(\theta,\cdot)$ is continuous on $\Omega$ for every $\theta\in\Theta$. A sequence $Y^n$ converges to $Y$ in probability if $\mathbb P(|Y^n-Y|\ge\epsilon)\to0$ as $n\to\infty$ for every $\epsilon>0$. This page states the finite case only.

**Theorem.** Suppose $\mathbb P(X^n_{i,0}=1\mid\theta_{i,0}=\theta,z_i=z)=q_0(\theta,z)$ for a function $q_0:\Theta\times\Omega\to[0,1]$. Suppose also that the initial occupied empirical measure has the deterministic limit $q_0(\theta,z)\,\pi(d\theta)\,\zeta(z)\,dz$, that is, for every continuous $h$ on $\Theta\times\Omega$, $n^{-1}\sum_{i=1}^nX^n_{i,0}h(\theta_{i,0},z_i)$ converges in probability to $\int_\Omega\int_\Theta h(\theta,z)q_0(\theta,z)\,\pi(d\theta)\,\zeta(z)\,dz$. Define recursively

$$\psi_t(z)=\int_\Omega D(z,\tilde z)\Bigl(\int_\Theta a(\theta)\,q_t(\theta,\tilde z)\,\pi(d\theta)\Bigr)\zeta(\tilde z)\,d\tilde z,$$

$$q_{t+1}(\theta,z)=\int_\Theta\Bigl[s(\eta)\,q_t(\eta,z)+f(\psi_t(z);\eta)\bigl(1-q_t(\eta,z)\bigr)\Bigr]P^\ast(\theta,d\eta).$$

If $X^n_{i,0}\to X_{i,0}$ in probability, then $X^n_{i,t}\to X_{i,t}$ in probability for every $t$, where $(X_{i,t},\theta_{i,t},z_i)$ is the Markov chain with $\mathbb P(X_{i,t+1}=1\mid X_{i,t},\theta_{i,t}=\theta,z_i)=s(\theta)X_{i,t}+f(\psi_t(z_i);\theta)(1-X_{i,t})$. Asymptotically, each patch evolves independently of the rest of the metapopulation (propagation of chaos).

## Expansion

Irreducibility and aperiodicity give $(\theta_{i,t},z_i)\Rightarrow\pi\otimes\zeta$, so location and characteristic become asymptotically independent. The key step is a weak law of large numbers for the empirical measure $\mu_{n,t}$ of occupied patches weighted by $(\theta,z)$. This measure is defined by $\int h\,d\mu_{n,t}=n^{-1}\sum_iX^n_{i,t}h(\theta_{i,t},z_i)$. If $\mu_{n,t}$ converges to a deterministic measure, then the scaled connectivity $n^{-1}\sum_jX_{j,t}D(z_i,z_j)a(\theta_{j,t})$ converges in probability to a deterministic function of $z_i$, so the transition of patch $i$ decouples from the others. Induction on $t$ propagates the deterministic limit through the measure-valued recursion. The induction starts from the deterministic limit of $\mu_{n,0}$, which the theorem assumes.

## Sources

- R. McVinish, P. K. Pollett, Y. S. Chan, "A metapopulation model with Markovian landscape dynamics", arXiv (2014). Theorem 3.2 (Section 3). <https://doi.org/10.48550/arXiv.1412.0719>. Published version: Theoretical Population Biology 112 (2016), 80–96, <https://doi.org/10.1016/j.tpb.2016.08.005>; the locator refers to the arXiv version.
