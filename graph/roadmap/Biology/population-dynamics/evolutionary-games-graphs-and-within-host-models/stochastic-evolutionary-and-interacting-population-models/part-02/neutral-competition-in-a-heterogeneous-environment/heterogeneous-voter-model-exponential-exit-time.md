# Heterogeneous voter model: exponential exit time

This page is about a two-species voter model on $N$ sites with quenched, balanced habitat preferences. It asks how long the macroscopic state stays near the coexistence equilibrium of its mean-field limit before it leaves a fixed neighbourhood, and so how long absorption into monodominance takes.

**Model.** $N$ sites each hold one of two species, $\eta_i \in \{0,1\}$. The environment is a quenched i.i.d. field $h_1, \dots, h_N \in \{0,1\}$ with $\mathbb P(h_i = 1) = q \in (0,1)$, giving each site a preferred species; fix $\rho \in [0,1]$. At rate $1$ each site $i$ picks a uniformly random site $j$; if $\eta_j = h_i$ it copies $\eta_j$, and if $\eta_j \ne h_i$ it copies $\eta_j$ only with probability $\rho$. Track the macroscopic order parameters

$$m_N^+ = \frac1N\sum_{i} h_i\eta_i, \qquad m_N^- = \frac1N\sum_i (1-h_i)\eta_i,$$

the fractions of sites occupied by species $1$ in habitats preferring $1$ and $0$, respectively. Let $T_N$ be the time to reach monodominance (one of the two absorbing states).

**Balanced environment.** When $q = 1/2$, for $\mathbf x = (x,y) \in [0,1/2]^2$ define the local rates $r_1(\mathbf x) = (1/2 - x)(x+y)$, $l_1(\mathbf x) = \rho x(1-x-y)$, $r_2(\mathbf x) = \rho(1/2 - y)(x+y)$, $l_2(\mathbf x) = y(1-x-y)$. The pair $(m_N^+, m_N^-)$ is a jump Markov process whose $i$-th coordinate increases by $1/N$ at rate $N r_i$ and decreases by $1/N$ at rate $N l_i$. Its limiting vector field is $b = (r_1 - l_1, r_2 - l_2)$. For $\rho < 1$ the point $\mathbf z = \big(\frac{1}{2(1+\rho)}, \frac{\rho}{2(1+\rho)}\big)$ is the interior (coexistence) equilibrium of $b$ in $[0,1/2]^2$.

**Quasipotential.** Let $H(\mathbf x, \boldsymbol\alpha) = \sum_{i=1}^2 [r_i(\mathbf x)(e^{\alpha_i} - 1) + l_i(\mathbf x)(e^{-\alpha_i} - 1)]$ be the Hamiltonian and $L(\mathbf x, \boldsymbol\beta) = \sup_{\boldsymbol\alpha \in \mathbb R^2}\{\langle \boldsymbol\beta, \boldsymbol\alpha\rangle - H(\mathbf x, \boldsymbol\alpha)\}$ its Legendre transform. The action of a path $\phi : [0,T] \to \mathbb R^2$ is $S_T(\phi) = \int_0^T L(\phi(t), \dot\phi(t))\,dt$, set to $+\infty$ if $\phi$ is not absolutely continuous. The Freidlin–Wentzell quasipotential relative to $\mathbf z$ is $V(\mathbf x) = \inf\{S_T(\phi) : T > 0,\ \phi(0) = \mathbf z,\ \phi(T) = \mathbf x\}$ for $\mathbf x \in [0,1/2]^2$.

**Exit time.** Let $D \ni \mathbf z$ be a domain with smooth boundary $\partial D \subseteq (0,1/2)^2$ on which the limiting vector field $b$ points strictly into $D$, and let $\tau_N$ be the first time $(m_N^+, m_N^-)$ leaves $D$; by construction $\tau_N \le T_N$. For a fixed realization $h = (h_1, \dots, h_N)$ of the environment, $\mathbb P_h$ is the law of the process given $h$. Set $V_{\partial D} = \min_{\mathbf x \in \partial D} V(\mathbf x)$.

**Theorem.** Let $q = 1/2$ and $\rho < 1$. Then $V(\mathbf x) > 0$ for $\mathbf x \ne \mathbf z$, and for almost every realization of the environment and every $\varepsilon > 0$,

$$\lim_{N\to\infty}\mathbb P_h\Big(e^{N(V_{\partial D} - \varepsilon)} \le \tau_N \le e^{N(V_{\partial D} + \varepsilon)}\Big) = 1, \qquad V_{\partial D} = \min_{\mathbf x \in \partial D} V(\mathbf x) > 0.$$

In particular the absorption time satisfies $T_N \ge \tau_N \ge e^{N(V_{\partial D} - \varepsilon)}$ with probability tending to $1$; no matching upper bound on $T_N$ is claimed.

## Remarks

The source's claims beyond the statement above. For $\rho = 1$ the model is the neutral voter (Moran) model, whose mean absorption time is $\sim N\ln 2$ (Section 2). For $q = 1/2$, any amount of habitat heterogeneity ($\rho < 1$) turns the linear-in-$N$ fixation time of neutral drift into an exponentially long coexistence: the time to leave a neighbourhood of $\mathbf z$, and hence to reach the absorbing states, grows exponentially in $N$ (Section 3, after Theorem 2). For $q = 1/2$ and a start at $\mathbf z$, the rescaled fluctuations $\sqrt N\,(m_N - \mathbf z)$ converge to a Gauss–Markov (Ornstein–Uhlenbeck) process whose drift carries an additional quenched Gaussian term from the normal fluctuations of the environment (Section 4, Theorem 3).

## Sources

- Claudio Borile, Paolo Dai Pra, Markus Fischer, Marco Formentin, "Time to absorption for a heterogeneous neutral competition model", arXiv (2013). Section 2 (the model); Section 3, Theorem 2; Section 4, Theorem 3. <https://doi.org/10.48550/arXiv.1311.4368>. Published version: Journal of Statistical Physics 156(1) (2014), 119–130, <https://doi.org/10.1007/s10955-014-0989-8>; the locator refers to the arXiv version.
