# Equivalence of cyclic systems and a scalar DDE

This page asks when a cyclic, possibly delayed, compartmental system started from given histories can be replaced by one scalar distributed delay differential equation for its last compartment, and how the initial data of the two formulations correspond.

**Setting.** Consider the cyclic, possibly delayed, compartmental system

$$\frac{d}{dt}x_i(t)=f_i\Big(\int_0^\infty x_{i-1}(t-\phi)\,K_i(\phi)\,d\phi\Big)-\mu\big(x_n(t)\big)\,x_i(t),\qquad i=1,\dots,n\ (\text{indices mod } n),$$

where $t$ is time, $x_1,\dots,x_n$ are the compartment states (indices mod $n$, so $x_0=x_n$), $\phi\ge0$ is a delay, each $K_i$ ($i=1,\dots,n$, including $K_n$ for the last compartment) is a probability density on $[0,\infty)$ and the transit functions $f_i$ ($i=1,\dots,n$, including $f_n$ for the last compartment) may be nonlinear. The removal rate $\mu$ is the same in every compartment and depends only on the last compartment. With $K_i=\delta_{\tau_i}$, the unit point mass at a delay $\tau_i\ge0$, this covers cyclic feedback systems with discrete delays (such as lac operon or Goodwin-type negative feedback loops). With $K_i=\delta_0$ it covers cyclic ODEs.

The history segment of $x_n$ at time $t$ is the function $x_{n,t}(\theta)=x_n(t+\theta)$ for $\theta<0$. The functionals $G_i$ of [Chain reduction for cyclic delay systems](chain-reduction-for-cyclic-delay-systems.md) are $G_0(x_{n,t})=x_n(t)$ and, for $i=1,\dots,n-1$,

$$G_i(x_{n,t})=\int_0^\infty f_i\Big(\int_0^\infty G_{i-1}(x_{n,t-s-\phi})K_i(\phi)\,d\phi\Big)\exp\Big(-\int_{t-s}^t\mu(x_n(u))\,du\Big)ds,$$

where $s\ge0$ is the time since entry into compartment $i$ and $u$ runs over the times from $t-s$ to $t$. Along such solutions $x_i(t)=G_i(x_{n,t})$.

Let $t_0$ be the initial time. For each $i=1,\dots,n$, $\xi_i$ is a given function on $(-\infty,t_0]$, the history of $x_i$: so $\xi_1$ is the history of $x_1$, $\xi_{n-1}$ is the history of $x_{n-1}$ and $\xi_n$ is the history of $x_n$. In the equation below, $G_{n-1}(x_n(t-\phi))$ stands for $G_{n-1}$ applied to the history segment $x_{n,t-\phi}$, and $G_i(\xi_n)$ stands for $G_i$ applied to the history segments of $\xi_n$.

**Theorem.** Let the initial data $x_i(s)=\xi_i(s)$, $s\le t_0$, be *compatible*: $\xi_i=G_i(\xi_n)$ for $i=1,\dots,n-1$, i.e. the intermediate histories are the ones the cyclic structure produces from the history of $x_n$ (this constrains $\xi_1,\dots,\xi_{n-1}$; arbitrary histories need not be of this form). Then the system is equivalent to the scalar distributed delay differential equation

$$\frac{d}{dt}x_n(t)=f_n\Big(\int_0^\infty G_{n-1}\big(x_n(t-\phi)\big)K_n(\phi)\,d\phi\Big)-\mu(x_n(t))\,x_n(t),$$

with history function $\psi=\xi_n$, so that $\xi_i=G_i(\psi)$.

## Proof sketch

Each stage is still linear in its own variable once the removal rate is known, so it can be solved explicitly as a functional of its input and of $x_n$. The cyclic structure closes the loop on a single variable. The scalar distributed DDE therefore carries all the dynamics, and stability or oscillation results for scalar delay equations transfer to multi-stage biological feedback loops. Conversely, a distributed DDE can be realized by a finite-dimensional system only for special kernels, so the equivalence is between phase spaces of different dimension.

## Sources

- Tyler Cassidy, "Distributed Delay Differential Equation Representations of Cyclic Differential Equations", *SIAM Journal on Applied Mathematics* 81 (2021), 1742–1766, <https://doi.org/10.1137/20m1351606>. Preprint version: arXiv:2007.03173 (2020), Section 2, Theorems 2.2–2.3, <https://doi.org/10.48550/arXiv.2007.03173>.
