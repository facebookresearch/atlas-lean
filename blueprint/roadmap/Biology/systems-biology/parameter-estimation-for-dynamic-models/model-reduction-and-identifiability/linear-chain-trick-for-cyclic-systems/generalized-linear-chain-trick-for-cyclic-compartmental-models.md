# Generalized linear chain trick for cyclic compartmental models

**Setting.** Consider the cyclic, possibly delayed, compartmental system

$$\frac{d}{dt}x_i(t)=f_i\Big(\int_0^\infty x_{i-1}(t-\phi)\,K_i(\phi)\,d\phi\Big)-\mu\big(x_n(t)\big)\,x_i(t),\qquad i=1,\dots,n\ (\text{indices mod } n),$$

where each $K_i$ is a probability density and the transit functions $f_i$ may be nonlinear. The removal rate $\mu$ is the same in every compartment and depends only on the last compartment. With $K_i=\delta_{\tau_i}$ this covers cyclic feedback systems with discrete delays (such as lac operon or Goodwin-type negative feedback loops). With $K_i=\delta_0$ it covers cyclic ODEs.

**Theorem.**

1. Along solutions defined on all of $(-\infty, t]$ (so that every stage equation holds for the whole past and the integrals below converge) whose past decays in the sense $\lim_{\sigma\to-\infty}x_i(\sigma)\exp\big(-\int_\sigma^t\mu(x_n(u))\,du\big)=0$ (a bounded past together with $\mu$ bounded below by a positive constant suffices), each intermediate compartment is a functional of the history of the previous one and of $x_n$:

$$x_i(t)=\int_0^\infty f_i\Big(\int_0^\infty x_{i-1}(t-s-\phi)K_i(\phi)\,d\phi\Big)\exp\Big(-\int_{t-s}^t\mu(x_n(u))\,du\Big)ds .$$

Iterating gives $x_i(t)=G_i(x_{n,t})$, a functional of the history segment $x_{n,t}$ of $x_n$ alone. The decay condition is needed: variation of constants leaves exactly this boundary term, and with $f_i=0$ and $\mu\equiv1$ the function $x_i(t)=e^{-t}$ solves every stage equation on the whole line while the integral is $0$. The source's Lemma 2.1 states the formula with no such condition.
2. Let the initial data $x_i(s)=\xi_i(s)$, $s\le t_0$, be *compatible*: $\xi_i=G_i(\xi_n)$ for $i=1,\dots,n-1$, i.e. the intermediate histories are the ones the cyclic structure produces from the history of $x_n$ (this constrains $\xi_1,\dots,\xi_{n-1}$; arbitrary histories need not be of this form). Then the system is equivalent to the scalar distributed delay differential equation

$$\frac{d}{dt}x_n(t)=f_n\Big(\int_0^\infty G_{n-1}\big(x_n(t-\phi)\big)K_n(\phi)\,d\phi\Big)-\mu(x_n(t))\,x_n(t),$$

with history function $\psi=\xi_n$, so that $\xi_i=G_i(\psi)$.
3. Assume $\mu\le\mu_{\max}$, $f_i(0)=0$ and $f_i(x)>0$ for $x>0$ ($i=1,\dots,n$). If the history $\psi=\xi_n$ of the scalar equation in item 2 is nonnegative, $\xi_n(s)\ge0$ for $s\le t_0$, and positive in the averaged sense,

$$\int_0^\infty \xi_n(t_0-\phi)\,K_i(\phi)\,d\phi>0\qquad\text{for each } i=1,\dots,n,$$

then $x_n(t)\ge0$ for all $t>t_0$.

The source's Proposition 3.1 prints only the averaged condition, as $\int_{-\infty}^{0} \xi_n(0-\phi)K_{i}(\phi)\, d\phi > 0$ for $i=1,\dots,n$, with no sign condition on $\xi_n$. The page adds nonnegative histories and writes the integral over the support $[0,\infty)$ of $K_i$, because without nonnegativity the conclusion fails: take $n=2$, $K_1=K_2=\delta_1$, $f_1(x)=f_2(x)=x^2$, $\mu\equiv1$, $t_0=0$ and a continuous $\xi_2$ with $\xi_2(s)=1$ for $s\le-1/2$ and $\xi_2(0)=-1$. The averaged condition holds (both averages equal $\xi_2(-1)=1$), but $x_2(0)=-1$, so $x_2(t)<0$ for small $t>0$. The source's Section 3 announces the result for "non-negative initial data", and its proof uses $x_n(0)\ge0$ through $x_n(t)\ge x_n(0)e^{-\mu_{\max}t}$.

## Proof sketch

When transit rates are constant and $\mu$ is constant, solving each linear stage by variation of constants and composing the gamma kernels gives the classical linear chain trick: a chain of exponential stages equals an Erlang-distributed delay. The generalization keeps nonlinear $f_i$ and state-dependent removal. Each stage is still linear in its own variable once the removal rate is known, so it can be solved explicitly as a functional of its input and of $x_n$. The cyclic structure closes the loop on a single variable. The scalar distributed DDE therefore carries all the dynamics, and stability or oscillation results for scalar delay equations transfer to multi-stage biological feedback loops. Conversely, a distributed DDE can be realized by a finite-dimensional system only for special kernels, so the equivalence is between phase spaces of different dimension.

## Sources

- Tyler Cassidy, "Distributed Delay Differential Equation Representations of Cyclic Differential Equations", *SIAM Journal on Applied Mathematics* 81 (2021), 1742–1766, <https://doi.org/10.1137/20m1351606>. Preprint version: arXiv:2007.03173 (2020), Section 2 (cyclic system, Lemma 2.1, Theorems 2.2–2.3 reduction to a scalar distributed DDE), Section 3 (non-negativity, Proposition 3.1), Section 4 (examples), <https://doi.org/10.48550/arXiv.2007.03173>.
