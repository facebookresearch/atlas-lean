# Chain reduction for cyclic compartmental models

This page is about the intermediate compartments of a cyclic, possibly delayed, compartmental system. The system has nonlinear transit functions and one removal rate that all compartments share. It asks how each compartment can be written through the past of the compartment before it and the past of the last compartment.

**Setting.** Consider the cyclic, possibly delayed, compartmental system
$$\frac{d}{dt}x_i(t)=f_i\Big(\int_0^\infty x_{i-1}(t-\phi)\,K_i(\phi)\,d\phi\Big)-\mu\big(x_n(t)\big)\,x_i(t),\qquad i=1,\dots,n\ (\text{indices mod } n),$$
where $x_i(t)$ is the content of compartment $i$ at time $t$, each $K_i$ is a probability density on $[0,\infty)$ and the transit functions $f_i$ may be nonlinear. The removal rate $\mu$ is the same in every compartment and depends only on the last compartment. With $K_i=\delta_{\tau_i}$ this covers cyclic feedback systems with discrete delays (such as lac operon or Goodwin-type negative feedback loops). With $K_i=\delta_0$ it covers cyclic ODEs.

**Notation.** $x_{n,t}$ is the history segment of $x_n$ at time $t$, that is $x_{n,t}(\theta)=x_n(t+\theta)$ for $\theta\in(-\infty,0)$. The functionals $G_i$ are defined by $G_0(x_{n,t})=x_n(t)$ and, for $i=1,\dots,n-1$,
$$G_i(x_{n,t})=\int_0^\infty f_i\Big(\int_0^\infty G_{i-1}(x_{n,t-s-\phi})\,K_i(\phi)\,d\phi\Big)\exp\Big(-\int_{t-s}^t\mu(x_n(u))\,du\Big)ds .$$

**Lemma.** Along solutions defined on all of $(-\infty, t]$ (so that every stage equation holds for the whole past and the integrals below converge) whose past decays in the sense $\lim_{\sigma\to-\infty}x_i(\sigma)\exp\big(-\int_\sigma^t\mu(x_n(u))\,du\big)=0$ (a bounded past together with $\mu$ bounded below by a positive constant suffices), each intermediate compartment is a functional of the history of the previous one and of $x_n$:
$$x_i(t)=\int_0^\infty f_i\Big(\int_0^\infty x_{i-1}(t-s-\phi)K_i(\phi)\,d\phi\Big)\exp\Big(-\int_{t-s}^t\mu(x_n(u))\,du\Big)ds .$$
Iterating gives $x_i(t)=G_i(x_{n,t})$, a functional of the history segment $x_{n,t}$ of $x_n$ alone.

## Remarks

The decay condition is needed. Variation of constants leaves exactly this boundary term. With $f_i=0$ and $\mu\equiv1$, the function $x_i(t)=e^{-t}$ solves every stage equation on the whole line, but the integral is $0$. The source's Lemma 2.1 states the formula with no such condition.

## Proof sketch

Each stage is linear in its own variable once the removal rate is known. So it can be solved explicitly by variation of constants, as a functional of its input and of $x_n$. When transit rates are constant and $\mu$ is constant, solving each linear stage this way and composing the gamma kernels gives the classical linear chain trick: a chain of exponential stages equals an Erlang-distributed delay. The generalization keeps nonlinear $f_i$ and state-dependent removal.

## Sources

- Tyler Cassidy, "Distributed Delay Differential Equation Representations of Cyclic Differential Equations", *SIAM Journal on Applied Mathematics* 81 (2021), 1742–1766, <https://doi.org/10.1137/20m1351606>. Preprint version: arXiv:2007.03173 (2020), Lemma 2.1 (Section 2), <https://doi.org/10.48550/arXiv.2007.03173>.
