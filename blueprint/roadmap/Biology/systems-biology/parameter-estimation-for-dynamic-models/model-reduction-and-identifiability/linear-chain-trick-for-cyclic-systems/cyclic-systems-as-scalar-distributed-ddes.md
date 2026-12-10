# Cyclic systems as scalar distributed DDEs

This page asks when a cyclic, possibly delayed, compartmental system can be replaced by a single scalar equation in its last compartment. The system has nonlinear transit and one removal rate that all compartments share. The page also asks how the initial data must match between the two formulations.

**Setting.** Consider the cyclic, possibly delayed, compartmental system
$$\frac{d}{dt}x_i(t)=f_i\Big(\int_0^\infty x_{i-1}(t-\phi)\,K_i(\phi)\,d\phi\Big)-\mu\big(x_n(t)\big)\,x_i(t),\qquad i=1,\dots,n\ (\text{indices mod } n),$$
where $x_i(t)$ is the content of compartment $i$ at time $t$, each $K_i$ is a probability density on $[0,\infty)$ and the transit functions $f_i$ may be nonlinear. The removal rate $\mu$ is the same in every compartment and depends only on the last compartment. With $K_i=\delta_{\tau_i}$ this covers cyclic feedback systems with discrete delays (such as lac operon or Goodwin-type negative feedback loops). With $K_i=\delta_0$ it covers cyclic ODEs.

**Notation.** $x_{n,t}$ is the history segment of $x_n$ at time $t$, that is $x_{n,t}(\theta)=x_n(t+\theta)$ for $\theta\in(-\infty,0)$. The functionals $G_i$ are defined by $G_0(x_{n,t})=x_n(t)$ and, for $i=1,\dots,n-1$,
$$G_i(x_{n,t})=\int_0^\infty f_i\Big(\int_0^\infty G_{i-1}(x_{n,t-s-\phi})\,K_i(\phi)\,d\phi\Big)\exp\Big(-\int_{t-s}^t\mu(x_n(u))\,du\Big)ds .$$
By [Chain reduction for cyclic compartmental models](chain-reduction-for-cyclic-compartmental-models.md), along solutions whose past decays, $x_i(t)=G_i(x_{n,t})$.

The initial time is $t_0$. For each $i=1,\dots,n$, the history $\xi_i$ is a given function on $(-\infty,t_0]$: it prescribes the past of compartment $i$, so that $x_i(s)=\xi_i(s)$ for $s\le t_0$. In particular $\xi_1,\dots,\xi_{n-1}$ are the histories of the intermediate compartments and $\xi_n$ is the history of the last compartment. The history function $\psi$ of the scalar equation below is the function on $(-\infty,t_0]$ that prescribes $x_n(s)=\psi(s)$ for $s\le t_0$.

**Theorem.** Let the initial data $x_i(s)=\xi_i(s)$, $s\le t_0$, be *compatible*: $\xi_i=G_i(\xi_n)$ for $i=1,\dots,n-1$, i.e. the intermediate histories are the ones the cyclic structure produces from the history of $x_n$ (this constrains $\xi_1,\dots,\xi_{n-1}$; arbitrary histories need not be of this form). Then the system is equivalent to the scalar distributed delay differential equation
$$\frac{d}{dt}x_n(t)=f_n\Big(\int_0^\infty G_{n-1}\big(x_n(t-\phi)\big)K_n(\phi)\,d\phi\Big)-\mu(x_n(t))\,x_n(t),$$
with history function $\psi=\xi_n$, so that $\xi_i=G_i(\psi)$.

## Proof sketch

The cyclic structure closes the loop on a single variable. Every intermediate compartment is a functional of the history of $x_n$, so the scalar distributed DDE carries all the dynamics. Stability or oscillation results for scalar delay equations therefore transfer to multi-stage biological feedback loops. Conversely, a distributed DDE can be realized by a finite-dimensional system only for special kernels, so the equivalence is between phase spaces of different dimension.

## Sources

- Tyler Cassidy, "Distributed Delay Differential Equation Representations of Cyclic Differential Equations", *SIAM Journal on Applied Mathematics* 81 (2021), 1742–1766, <https://doi.org/10.1137/20m1351606>. Preprint version: arXiv:2007.03173 (2020), Theorem 2.2 (Section 2), <https://doi.org/10.48550/arXiv.2007.03173>.
