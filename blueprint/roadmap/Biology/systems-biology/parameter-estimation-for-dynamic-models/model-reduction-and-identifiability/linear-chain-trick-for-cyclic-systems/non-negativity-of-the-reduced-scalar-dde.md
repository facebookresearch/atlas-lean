# Non-negativity of the reduced scalar DDE

This page asks which histories keep the solution of the scalar distributed delay differential equation obtained from a cyclic compartmental system non-negative, as biological concentrations must be.

**Setting.** Consider the cyclic, possibly delayed, compartmental system

$$\frac{d}{dt}x_i(t)=f_i\Big(\int_0^\infty x_{i-1}(t-\phi)\,K_i(\phi)\,d\phi\Big)-\mu\big(x_n(t)\big)\,x_i(t),\qquad i=1,\dots,n\ (\text{indices mod } n),$$

where $t$ is time, $x_1,\dots,x_n$ are the compartment states (indices mod $n$, so $x_0=x_n$), $\phi\ge0$ is a delay, each $K_i$ ($i=1,\dots,n$) is a probability density on $[0,\infty)$ and the transit functions $f_i$ ($i=1,\dots,n$) may be nonlinear. The removal rate $\mu$ is the same in every compartment and depends only on the last compartment. The symbol $\mu_{\max}$ denotes a real constant that bounds the removal rate from above, so $\mu(x)\le\mu_{\max}$ for every state $x$. The history segment of $x_n$ at time $t$ is the function $x_{n,t}(\theta)=x_n(t+\theta)$ for $\theta<0$. Write $G_0(x_{n,t})=x_n(t)$ and, for $i=1,\dots,n-1$,

$$G_i(x_{n,t})=\int_0^\infty f_i\Big(\int_0^\infty G_{i-1}(x_{n,t-s-\phi})K_i(\phi)\,d\phi\Big)\exp\Big(-\int_{t-s}^t\mu(x_n(u))\,du\Big)ds,$$

where $s\ge0$ is the time since entry into compartment $i$ and $u$ runs over the times from $t-s$ to $t$. Let $t_0$ be the initial time and $\xi_n$ the given history of $x_n$, so $x_n(s)=\xi_n(s)$ for $s\le t_0$. By [Equivalence of cyclic systems and a scalar DDE](equivalence-of-cyclic-systems-and-a-scalar-dde.md), for compatible initial data the system is equivalent to the scalar distributed delay differential equation

$$\frac{d}{dt}x_n(t)=f_n\Big(\int_0^\infty G_{n-1}\big(x_n(t-\phi)\big)K_n(\phi)\,d\phi\Big)-\mu(x_n(t))\,x_n(t),$$

where $G_{n-1}(x_n(t-\phi))$ stands for $G_{n-1}$ applied to the history segment $x_{n,t-\phi}$, with history function $\psi=\xi_n$.

**Proposition.** Assume $\mu\le\mu_{\max}$, $f_i(0)=0$ and $f_i(x)>0$ for real $x>0$ ($i=1,\dots,n$). If the history $\psi=\xi_n$ of the scalar equation above is nonnegative, $\xi_n(s)\ge0$ for $s\le t_0$, and positive in the averaged sense,

$$\int_0^\infty \xi_n(t_0-\phi)\,K_i(\phi)\,d\phi>0\qquad\text{for each } i=1,\dots,n,$$

then $x_n(t)\ge0$ for all $t>t_0$.

## Remarks

The source's Proposition 3.1 prints only the averaged condition, as $\int_{-\infty}^{0} \xi_n(0-\phi)K_{i}(\phi)\, d\phi > 0$ for $i=1,\dots,n$, with no sign condition on $\xi_n$. This page adds nonnegative histories and writes the integral over the support $[0,\infty)$ of $K_i$, because without nonnegativity the conclusion fails: take $n=2$, $K_1=K_2=\delta_1$ (the unit point mass at delay $1$), $f_1(x)=f_2(x)=x^2$, $\mu\equiv1$, $t_0=0$ and a continuous $\xi_2$ with $\xi_2(s)=1$ for $s\le-1/2$ and $\xi_2(0)=-1$. The averaged condition holds (both averages equal $\xi_2(-1)=1$), but $x_2(0)=-1$, so $x_2(t)<0$ for small $t>0$. The source's Section 3 announces the result for "non-negative initial data", and its proof uses $x_n(0)\ge0$ through $x_n(t)\ge x_n(0)e^{-\mu_{\max}t}$.

## Sources

- Tyler Cassidy, "Distributed Delay Differential Equation Representations of Cyclic Differential Equations", *SIAM Journal on Applied Mathematics* 81 (2021), 1742–1766, <https://doi.org/10.1137/20m1351606>. Preprint version: arXiv:2007.03173 (2020), Section 3, Proposition 3.1, <https://doi.org/10.48550/arXiv.2007.03173>.
