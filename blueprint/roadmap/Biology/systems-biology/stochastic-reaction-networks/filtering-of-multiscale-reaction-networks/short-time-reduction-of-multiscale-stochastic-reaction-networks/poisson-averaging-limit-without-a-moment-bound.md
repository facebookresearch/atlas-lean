# Poisson averaging limit without a moment bound

This page concerns multiscale stochastic reaction networks in which some species have counts of order one and the others have counts of order $N$. It asks which conditions on the reaction intensities and on the complexes give the limit of the low-copy and the scaled high-copy species on a finite time window without a moment bound on the low-copy counts.

**Setting.** Let $\mathcal{S}$ be a finite set of species, and let $|\mathcal{S}|$ be its number of elements. A complex is a linear combination of species with non-negative integer coefficients, identified with a vector in $\mathbb{Z}_{\ge0}^{|\mathcal{S}|}$. A reaction $y_r\to y_r'$ goes from the source complex $y_r$ to the product complex $y_r'$, and $S_i\in y_r$ means that the $i$th entry of $y_r$ is not zero. For $N=1,2,\dots$ let $X^N(t)\in\mathbb{Z}_{\ge0}^{|\mathcal{S}|}$ be the continuous-time Markov chain model of the reaction network: its entries are the species counts at time $t$, and reaction $y_r\to y_r'$ fires with intensity $\lambda^N_r$ and adds $y_r'-y_r$ to the state. Assume $N^{-\alpha}X^N(0)\to X_0>0$ for some $\alpha\in\{0,1\}^{|\mathcal{S}|}$, where $N^{-\alpha}x$ has entries $N^{-\alpha_i}x_i$ and $X_0$ is a vector with positive entries. This splits species into **discrete** ones ($\alpha_i=0$, counts $O(1)$) and **continuous** ones ($\alpha_i=1$, counts $O(N)$). Let $\pi_d$ and $\pi_c$ be the projections of a vector onto its discrete and onto its continuous entries, and write $X^N=(X^N_d,X^N_c)$ with $X^N_d=\pi_d(X^N)$ and $X^N_c=\pi_c(X^N)$. Write each intensity as a function $\lambda^N_r(v,u)$ of the discrete counts $v$ and the continuous counts $u$. With $\beta_r=\max_{S_i\in y_r}\alpha_i$, assume $N^{-\beta_r}\lambda^N_r(v,\lfloor Nw\rfloor)\to\lambda_r(v,w)$ uniformly on compacts, where $w\ge0$ is a vector of continuous concentrations, $\lfloor\cdot\rfloor$ is the integer part taken entrywise, and each limit $\lambda_r$ is not identically zero and locally Lipschitz. Let $\mathcal{R}^*=\{y\to y':\pi_c(y)\ne 0\}$ be the fast reactions (sources containing a continuous species). For fixed continuous concentrations $w>0$, the projection of $\mathcal{R}^*$ onto the discrete species defines a stochastic network $\mathcal{S}^w_d$ on the discrete species: its reactions are the $\pi_d(y_r)\to\pi_d(y_r')$ with $y_r\to y_r'\in\mathcal{R}^*$ and $\pi_d(y_r)\ne\pi_d(y_r')$, and the intensity of each is the sum of $\lambda_r(\cdot,w)$ over the fast reactions with that projection. For vectors $a,b$ with non-negative entries, $a^b=\prod_i a_i^{b_i}$ (with $0^0=1$) and, for integer vectors, $a!=\prod_i a_i!$.

**Assumptions.** (A1) every discrete species is produced or consumed by at least one fast reaction ($\beta_r=1$); (A2) for $y_r\to y_r'\in\mathcal{R}^*$, $\lambda_r(v,w)=\kappa_r(w)\,\frac{v!}{(v-\pi_d(y_r))!}$ for functions $\kappa_r$ with $\kappa_r(w)>0$ for $w>0$, the mass-action system $\mathcal{S}^w_d$ is complex balanced for every $w>0$ with complex-balanced equilibrium $q^w_d$ (a vector of positive concentrations of the discrete species), and its network is irreducible; (A3) for a fixed finite time $T>0$, the deterministic solution $z(t)$ of the reduced continuous system, whose rates are $\lambda_{c}(w)=\sum\kappa_r(w)(q^w_d)^{\pi_d(y_r)}$ over the fast reactions projected onto the continuous species, that is the solution of $z'(t)=\sum_{y_r\to y_r'\in\mathcal{R}^*}\kappa_r(z(t))\,(q^{z(t)}_d)^{\pi_d(y_r)}\,\pi_c(y_r'-y_r)$, exists and stays positive on $[0,T]$ from $z(0)=\pi_c(X_0)$. The moment bound (A4) is the condition $\sup_N\sup_{t\le T}\mathbb{E}[\psi(X^N_d(t))]<\infty$ for some locally bounded function $\psi\ge1$ of the discrete counts with $\psi(v)\to\infty$ as $\|v\|\to\infty$ that dominates all $\lambda_r(\cdot,w)$ for $w$ in compacts. It is not assumed here.

**Notation for the limits.** The time $t$ ranges over $[0,T]$, with $T$ as in (A3). $\sup_{t\in[0,T]}$ is the supremum over all times $t$ with $0\le t\le T$, and, for a number $\delta\in(0,T)$, $\sup_{t\in[\delta,T]}$ is the supremum over the times $t$ with $\delta\le t\le T$. $\int_0^t(\cdots)\,ds$ is the integral over the time variable $s$ from $0$ to $t$. $\mathbb{E}$ is expectation, and $|\cdot|$ is the absolute value of a number or the Euclidean norm of a vector. A quantity converges to $0$ in probability when, for every $\varepsilon>0$, the probability that it exceeds $\varepsilon$ tends to $0$. $J^{w}$ is a product-form Poisson random vector with mean $q^{w}_d$: its entries are independent Poisson variables whose means are the entries of $q^w_d$. For each reaction, $h_r$ and $\hat h_r$ are continuous positive real functions of the continuous concentrations $w$. A continuous real function $g$ of the discrete counts has polynomial growth when $|g(v)|\le C(1+\|v\|^n)$ for some constants $C$ and $n$, and it is bounded when $|g(v)|\le C$ for some constant $C$.

**Theorem.** Assume (A1)–(A3). If, for some continuous positive functions $h_r,\hat h_r$, the scaled intensities satisfy the upper bound $N^{-\beta_r}\lambda^N_r(v,\lfloor Nw\rfloor)\le\hat h_r(w)v^{\pi_d(y_r)}$ for every reaction and the lower bound $N^{-\beta_r}\lambda^N_r(v,\lfloor Nw\rfloor)\ge h_r(w)w^{\pi_c(y_r)}v^{\pi_d(y_r)}$ for every fast reaction $y_r\to y_r'\in\mathcal{R}^*$ (automatic for suitably rescaled mass-action kinetics) and every complex contains at most one discrete species with coefficient $1$, the same conclusions hold without (A4) for all continuous $g$ of polynomial growth (time-averaged) and all bounded continuous $g$ (fixed times). That is,

$$
\sup_{t\in[0,T]}\big|N^{-1}X^N_c(t)-z(t)\big|\xrightarrow[N\to\infty]{}0\quad\text{in probability},\qquad
\sup_{t\in[0,T]}\Big|\int_0^t\big(g(X^N_d(s))-\mathbb{E}[g(J^{z(s)})]\big)ds\Big|\to 0\ \text{ in probability}
$$

for every continuous $g$ of polynomial growth, and

$$
\sup_{t\in[\delta,T]}\big|\mathbb{E}[g(X^N_d(t))]-\mathbb{E}[g(J^{z(t)})]\big|\to0
$$

for every bounded continuous $g$ and each $\delta\in(0,T)$.

## Depends on

- [Complex-balanced concentrations](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)

## Proof depends on

- [Poisson averaging limit under a moment bound](poisson-averaging-limit-under-a-moment-bound.md)

## Sources

- David F. Anderson, Daniele Cappelletti and Thomas G. Kurtz, "Finite Time Distributions of Stochastically Modeled Chemical Systems with Absolute Concentration Robustness", *SIAM Journal on Applied Dynamical Systems* 16 (2017), 1309–1339, <https://doi.org/10.1137/16m1070773>. Preprint version: arXiv:1604.03388 (2016), <https://doi.org/10.48550/arXiv.1604.03388>. Corollary 3.2.
