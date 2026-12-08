# Binomial-Poisson chains have concentrating QSDs

This page is about a basic multitype population chain with Binomial deaths and Poisson births, under a small-noise scaling by the system size $N$. It asks whether this chain has quasi-stationary distributions, and whether these distributions fit the general picture of where quasi-stationary mass sits as $N$ grows.

**Model.** Let $\Delta = \mathbb{R}^d_{\ge 0}$, let $\Delta^o = \{x \in \Delta : x_i > 0 \text{ for all } i\}$ be its interior, and let $\partial\Delta = \Delta \setminus \Delta^o$ be its boundary. For a system size $N$, let $X^N_k$ be a Markov chain on the lattice $\Delta_N = \{x \in \mathbb{R}^d_{\ge 0} : Nx \in \mathbb{Z}^d\}$ of scaled type counts of a $d$-type population,

$$X^N_{k+1} = X^N_k + \tfrac{1}{N}\eta^N_{k+1}(X^N_k),$$

where the increment $\eta^N(x) \in \mathbb{Z}^d$ has law $\theta^N(\cdot\mid x)$. In the Binomial-Poisson model each individual dies with probability $1/N$ per step and type-$i$ births are Poisson: $\eta^N(x) = U - V$, where all coordinates of $U$ and $V$ are independent, $U_i$ is Poisson with mean $F_i(x)$ for a map $F:\Delta\to\mathbb R^d_{\ge 0}$, and $V_i$ is Binomial with $Nx_i$ trials and success probability $1/N$. Write $\Delta^o_N = \Delta^o \cap \Delta_N$, and write $\mathbb{P}_x$, $\mathbb{E}_x$ and $\mathbb{P}_\mu$ for the law and expectation of the chain started at $x$, or with initial law $\mu$. The boundary $\partial\Delta$ (some type extinct) is absorbing. A **quasi-stationary distribution** (QSD) is a probability $\mu_N$ on the interior $\Delta_N^o$ with $\mathbb{P}_{\mu_N}[X^N_k = j \mid X^N_k \in \Delta^o_N] = \mu_N(j)$ for all $j$ and $k$.

**Conditioned laws.** Let $\tau^N_\partial = \inf\{k \ge 0 : X^N_k \in \partial\Delta\}$ be the extinction time, and let $P^N_n f(x) = \mathbb{E}_x[f(X^N_n);\, \tau^N_\partial > n]$ for bounded $f$. For any start $x_N \in \Delta^o_N$, let $\delta_{x_N}P^N_n$ be the measure $A \mapsto P^N_n\mathbf{1}_A(x_N)$, where $\mathbf{1}_A$ is the indicator of $A$; so $\delta_{x_N}P^N_n(\mathbf{1}_{\Delta^o_N}) = \mathbb{P}_{x_N}(\tau^N_\partial > n)$, and $\delta_{x_N}P^N_n / \delta_{x_N}P^N_n(\mathbf{1}_{\Delta^o_N})$ is the law of $X^N_n$ given no extinction by step $n$. Convergence of these conditioned laws is taken as $n \to \infty$, for every start $x_N$.

**Flow.** Let $G = F - x$, that is $G(x) = F(x) - x$, and let $\varphi_t$ be the flow of $\dot\varphi = G(\varphi)$. Condition (ii) reads: the flow has finitely many closed chain-recurrence classes $K_1,\dots,K_v$ in the interior (for the absorption-preserving pseudo-orbit order), of which $K_1,\dots,K_l$ ($l<v$) are quasi-attractors; each $K_i$ has a point $x_i$ such that, for every $T>0$, $\{\varphi_t(x_i):t\ge T\}$ is dense in $K_i$; there are $\varepsilon,m>0$ with $G_i(x) > m x_i$ whenever $x\in\Delta^o$ and $x_i\le\varepsilon$; $\sup_{x\in\Delta:\,x_i\le\delta}G_i(x) \to 0$ as $\delta\to 0$; and (the growth condition) there are $\kappa>0$, $M>1$ with $\langle x, G(x)\rangle \le -\kappa\|x\|^2$ for $\|x\|\ge M$.

**Theorem.** (Binomial-Poisson model) If each individual dies with probability $1/N$ per step and type-$i$ births are $\mathrm{Poisson}(F_i(x))$, with $F$ bounded Lipschitz and $G = F - x$ satisfying (ii) without the growth condition, then for each $N$ the conditioned laws $\delta_{x_N}P^N_n / \delta_{x_N}P^N_n(\mathbf{1}_{\Delta^o_N})$ converge in total variation to a QSD $\mu_N$, the family $\{\mu_N\}$ is relatively compact, and the conclusions of [QSD limit points lie on interior attractors](qsd-limit-points-lie-on-interior-attractors.md) hold: every weak limit point $\mu$ is invariant under $\{\varphi_t\}$ and supported on $K_1 \cup \dots \cup K_l$, the interior attractors; and, with $\lambda_N = [\mathbb{P}_{\mu_N}(X^N_1 \in \Delta^o)]^N$, there are $c>0$ and $N_0$ with $\lambda_N \ge 1 - e^{-cN}$ for $N \ge N_0$.

## Depends on

- [QSD limit points lie on interior attractors](qsd-limit-points-lie-on-interior-attractors.md)

## Proof depends on

- [QSD limit points lie on interior attractors](qsd-limit-points-lie-on-interior-attractors.md)

## Sources

- Amarjit Budhiraja, Nicolas Fraiman and Adam Waterbury, "Asymptotics of Quasi-Stationary Distributions of Small Noise Stochastic Dynamical Systems in Unbounded Domains", arXiv:1911.06707 (2019), Section 2, Theorem 2.2, <https://doi.org/10.48550/arXiv.1911.06707>.
