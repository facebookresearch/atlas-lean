# Poisson averaging limit under a moment bound

This page concerns multiscale stochastic reaction networks in which some species have counts of order one and the others have counts of order $N$. It asks how the low-copy species and the scaled high-copy species behave on a finite time window as $N\to\infty$, when a uniform moment bound on the low-copy counts is assumed.

**Setting.** Let $\mathcal{S}$ be a finite set of species, and let $|\mathcal{S}|$ be its number of elements. A complex is a linear combination of species with non-negative integer coefficients, identified with a vector in $\mathbb{Z}_{\ge0}^{|\mathcal{S}|}$. A reaction $y_r\to y_r'$ goes from the source complex $y_r$ to the product complex $y_r'$, and $S_i\in y_r$ means that the $i$th entry of $y_r$ is not zero. For $N=1,2,\dots$ let $X^N(t)\in\mathbb{Z}_{\ge0}^{|\mathcal{S}|}$ be the continuous-time Markov chain model of the reaction network: its entries are the species counts at time $t$, and reaction $y_r\to y_r'$ fires with intensity $\lambda^N_r$ and adds $y_r'-y_r$ to the state. Assume $N^{-\alpha}X^N(0)\to X_0>0$ for some $\alpha\in\{0,1\}^{|\mathcal{S}|}$, where $N^{-\alpha}x$ has entries $N^{-\alpha_i}x_i$ and $X_0$ is a vector with positive entries. This splits species into **discrete** ones ($\alpha_i=0$, counts $O(1)$) and **continuous** ones ($\alpha_i=1$, counts $O(N)$). Let $\pi_d$ and $\pi_c$ be the projections of a vector onto its discrete and onto its continuous entries, and write $X^N=(X^N_d,X^N_c)$ with $X^N_d=\pi_d(X^N)$ and $X^N_c=\pi_c(X^N)$. Write each intensity as a function $\lambda^N_r(v,u)$ of the discrete counts $v$ and the continuous counts $u$. With $\beta_r=\max_{S_i\in y_r}\alpha_i$, assume $N^{-\beta_r}\lambda^N_r(v,\lfloor Nw\rfloor)\to\lambda_r(v,w)$ uniformly on compacts, where $w\ge0$ is a vector of continuous concentrations, $\lfloor\cdot\rfloor$ is the integer part taken entrywise, and each limit $\lambda_r$ is not identically zero and locally Lipschitz. Let $\mathcal{R}^*=\{y\to y':\pi_c(y)\ne 0\}$ be the fast reactions (sources containing a continuous species). For fixed continuous concentrations $w>0$, the projection of $\mathcal{R}^*$ onto the discrete species defines a stochastic network $\mathcal{S}^w_d$ on the discrete species: its reactions are the $\pi_d(y_r)\to\pi_d(y_r')$ with $y_r\to y_r'\in\mathcal{R}^*$ and $\pi_d(y_r)\ne\pi_d(y_r')$, and the intensity of each is the sum of $\lambda_r(\cdot,w)$ over the fast reactions with that projection. For vectors $a,b$ with non-negative entries, $a^b=\prod_i a_i^{b_i}$ (with $0^0=1$) and, for integer vectors, $a!=\prod_i a_i!$.

**Assumptions.** (A1) every discrete species is produced or consumed by at least one fast reaction ($\beta_r=1$); (A2) for $y_r\to y_r'\in\mathcal{R}^*$, $\lambda_r(v,w)=\kappa_r(w)\,\frac{v!}{(v-\pi_d(y_r))!}$ for functions $\kappa_r$ with $\kappa_r(w)>0$ for $w>0$, the mass-action system $\mathcal{S}^w_d$ is complex balanced for every $w>0$ with complex-balanced equilibrium $q^w_d$ (a vector of positive concentrations of the discrete species), and its network is irreducible; (A3) for a fixed finite time $T>0$, the deterministic solution $z(t)$ of the reduced continuous system, whose rates are $\lambda_{c}(w)=\sum\kappa_r(w)(q^w_d)^{\pi_d(y_r)}$ over the fast reactions projected onto the continuous species, that is the solution of $z'(t)=\sum_{y_r\to y_r'\in\mathcal{R}^*}\kappa_r(z(t))\,(q^{z(t)}_d)^{\pi_d(y_r)}\,\pi_c(y_r'-y_r)$, exists and stays positive on $[0,T]$ from $z(0)=\pi_c(X_0)$; (A4) a moment bound $\sup_N\sup_{t\le T}\mathbb{E}[\psi(X^N_d(t))]<\infty$ for some locally bounded $\psi\ge 1$ with $\psi(v)\to\infty$ dominating all $\lambda_r(\cdot,w)$ for $w$ in compacts, that is $\psi(v)\to\infty$ as $\|v\|\to\infty$ and $\sup_{w\in\Gamma}\sup_v\lambda_r(v,w)/\psi(v)<\infty$ for every reaction and every compact set $\Gamma$ of continuous concentrations.

**Notation for the limits.** The time $t$ ranges over $[0,T]$, with $T$ as in (A3). $\sup_{t\in[0,T]}$ is the supremum over all times $t$ with $0\le t\le T$, and, for a number $\delta\in(0,T)$, $\sup_{t\in[\delta,T]}$ is the supremum over the times $t$ with $\delta\le t\le T$. $\int_0^t(\cdots)\,ds$ is the integral over the time variable $s$ from $0$ to $t$. $\mathbb{E}$ is expectation, and $|\cdot|$ is the absolute value of a number or the Euclidean norm of a vector. A quantity converges to $0$ in probability when, for every $\varepsilon>0$, the probability that it exceeds $\varepsilon$ tends to $0$. A product-form Poisson random vector with mean $q$ has independent Poisson entries whose means are the entries of $q$. $g$ is a continuous real function of the discrete counts, and $|g(v)|/\psi(v)\to0$ is meant as $\|v\|\to\infty$.

**Theorem.** Under (A1)–(A4),

$$
\sup_{t\in[0,T]}\big|N^{-1}X^N_c(t)-z(t)\big|\xrightarrow[N\to\infty]{}0\quad\text{in probability},
$$

and, with $J^{w}$ a product-form Poisson random vector with mean $q^{w}_d$, for every continuous $g$ with $|g(v)|/\psi(v)\to0$,

$$
\sup_{t\in[0,T]}\Big|\int_0^t\big(g(X^N_d(s))-\mathbb{E}[g(J^{z(s)})]\big)ds\Big|\to 0\ \text{ in probability},\qquad
\sup_{t\in[\delta,T]}\big|\mathbb{E}[g(X^N_d(t))]-\mathbb{E}[g(J^{z(t)})]\big|\to0
$$

for each $\delta\in(0,T)$. So the low-copy species equilibrate instantaneously to the Poisson stationary law of the complex-balanced fast subsystem, slaved to the current continuous concentrations.

## Depends on

- [Complex-balanced concentrations](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)

## Proof depends on

- [Complex-balanced concentrations](../../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/is-complex-balanced.md)

## Proof sketch

This is a stochastic averaging principle in the style of Kurtz: the discrete species form a fast Markov chain whose generator, for frozen $w$, is that of $\mathcal{S}^w_d$. Complex balance makes its stationary law the product-form Poisson distribution with mean $q^w_d$ (Anderson–Craciun–Kurtz). The occupation measure of $X^N_d$ converges to $\int\delta_{s}\otimes\mathrm{Pois}(q^{z(s)}_d)\,ds$, and the continuous species follow the ODE obtained by averaging their rates against this law. Fixed-time convergence for $t\ge\delta$ uses the fast mixing of the discrete chain.

## Sources

- David F. Anderson, Daniele Cappelletti and Thomas G. Kurtz, "Finite Time Distributions of Stochastically Modeled Chemical Systems with Absolute Concentration Robustness", *SIAM Journal on Applied Dynamical Systems* 16 (2017), 1309–1339, <https://doi.org/10.1137/16m1070773>. Preprint version: arXiv:1604.03388 (2016), <https://doi.org/10.48550/arXiv.1604.03388>. Theorem 3.1.
