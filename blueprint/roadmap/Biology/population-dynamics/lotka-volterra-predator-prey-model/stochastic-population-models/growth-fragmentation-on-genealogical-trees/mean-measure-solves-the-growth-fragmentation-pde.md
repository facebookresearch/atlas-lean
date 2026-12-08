# Mean measure solves the growth-fragmentation PDE

This page concerns a population of cells on a binary genealogical tree. Cell sizes grow exponentially at individual, inherited rates, and cells split in half at a size-dependent rate. It asks which equation the mean number of living cells of a given size and growth rate obeys in time.

**Model.** Each cell $u$ of the binary genealogical tree $\mathcal{U} = \bigcup_{k \ge 0}\{0,1\}^k$ is born with size $\xi_u$ and an individual growth rate $\tau_u = v \in \mathcal{E}$, a compact subset of $(0,\infty)$. During its life its size grows exponentially, $\dot x = v x$, and it divides at size-dependent rate $B(x)$ into two daughters of half its size. Each daughter draws its growth rate from a Markov kernel $\rho(v,dv')$ given its mother's rate $v$. Assume $B$ is continuous, $B(0) = 0$ and $\int^\infty x^{-1}B(x)\,dx = \infty$, so every cell divides in finite time. Under these assumptions the piecewise deterministic Markov branching process is well defined, with almost surely no accumulation of division times.

**Notation.** Write $\mathcal{S} = [0,\infty)\times\mathcal{E}$ for the state space of (size, growth rate). Let $(X_i(t),V_i(t))$, $i = 1,2,\ldots$, be the sizes and growth rates of the cells alive at time $t$. Let $\mathbb{E}_\mu$ be the expectation when the ancestor's (size, growth rate) has law $\mu$. In the equation below, $\rho(v',v)$ stands for the kernel $\rho(v',dv)$ written as a density in $v$. A family of measures $n(t,dx,dv)$ on $\mathcal{S}$ is a weak solution when the following holds for every continuously differentiable test function $\varphi$ with compact support in the interior of $\mathcal{S}$:
$$ \frac{d}{dt}\langle n(t,\cdot),\varphi\rangle = \int_{\mathcal{S}}\big(v x\,\partial_x\varphi(x,v) - B(x)\varphi(x,v)\big)\,n(t,dx,dv) + 2\int_{\mathcal{S}} B(y)\int_{\mathcal{E}}\varphi(y/2,v)\,\rho(v',dv)\,n(t,dy,dv'). $$
Here $\langle n(t,\cdot),\varphi\rangle = \int_{\mathcal{S}}\varphi(x,v)\,n(t,dx,dv)$, and $n(0,\cdot)$ must equal the given initial measure.

**Theorem.** Let $\mu$ be the initial law of $(\text{size}, \text{growth rate})$ of the ancestor, and define $n(t,dx,dv)$ by
$$ \langle n(t,\cdot),\varphi\rangle = \mathbb{E}_\mu\Big[\sum_i \varphi\big(X_i(t),V_i(t)\big)\Big] $$
over all cells alive at time $t$. Then $n$ is a weak solution of the growth-fragmentation equation with variable growth rate
$$ \partial_t n(t,x,v) + v\,\partial_x\big(x\,n(t,x,v)\big) + B(x)\,n(t,x,v) = 4B(2x)\int_{\mathcal{E}}\rho(v',v)\,n(t,2x,dv'), \qquad n(0,\cdot) = \mu . $$

## Expansion

The PDE is the forward (Kolmogorov) equation of the branching process. Transport $v\partial_x(xn)$ comes from exponential growth, and loss $Bn$ comes from division. The gain term $4B(2x)n(2x)$ has one factor $2$ for the two daughters and another factor $2$ for the Jacobian of halving. A many-to-one formula through a tagged cell links tree averages to a single line of descent.

## Sources

- Marie Doumic, Marc Hoffmann, Nathalie Krell and Lydia Robert, "Statistical estimation of a growth-fragmentation model observed on a genealogical tree", arXiv:1210.3240 (2012), Section 2.2, Theorem 1, <https://doi.org/10.48550/arXiv.1210.3240>.
