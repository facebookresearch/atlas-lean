# Replicator dynamics of mean trait weights

This page concerns a large homogeneous metapopulation, without mutation, that starts with finitely many traits. It asks how the fraction of demes carrying each trait evolves in time when demes change trait only through migration followed by fixation.

**Setting.** A metapopulation has a very large number of demes of $N$ individuals with a heritable trait in $\mathbb{R}^d$, the demes being labelled by $r\in[0,1]$ in the limit of infinitely many demes. Each deme follows a Moran process with selection; mutation and migration are rare enough that each deme is monomorphic except during brief fixation events. The metapopulation is homogeneous: its rates do not depend on deme labels, so a resident of trait $x$ meets migrants of trait $y$ at migration rate $\lambda(x,y)$, and $\alpha(y,x)$ is the probability that a single individual of trait $y$ fixes in a deme of residents with trait $x$. The state at time $t$ is a probability measure $\nu_t$ on $[0,1]\times\mathbb{R}^d$, the distribution of (deme label, deme trait). The limit equation without mutation reads, for every bounded continuous function $\psi$ on $[0,1]\times\mathbb{R}^d$,

$$\frac{d}{dt}\iint\psi(r,x)\,\nu_t(dr,dx)=N^2\iint\nu_t(dr,dx)\iint\nu_t(dr',dy)\,\lambda(x,y)\,\alpha(y,x)\,[\psi(r,y)-\psi(r,x)].$$

It is the small-mutation limit of the large-metapopulation (McKean–Vlasov) equation: under the source's moment and regularity Assumptions 3 and 4 (mutation moves a trait $x$ to $x+\varepsilon h$ with $h$ drawn from a kernel $m(r,x,dh)$ satisfying $\sup_{r,x}\int\|h\|^\beta m(r,x,dh)<\infty$ for some $\beta>0$; the mutation rate $\theta$ is continuous and bounded; $\lambda\alpha$ is bounded and $\beta$-Hölder), letting $\varepsilon\to0$ removes the mutation term.

The metapopulation initially carries finitely many distinct traits $x^1,\dots,x^n$: $\nu_0(dr,dx)=\sum_{i=1}^n w^i_0(r)\,\delta_{x^i}(dx)\,dr$ with $w^i_0\ge0$ and $\sum_{i=1}^n\int_0^1 w^i_0(r)\,dr=1$. For each index $j\in\{1,\dots,n\}$, the mean weight of trait $x^j$ at time $t$ is $\bar w^j_t=\nu_t([0,1]\times\{x^j\})$, the fraction of demes carrying $x^j$; in particular $\bar w^i_t$ is the mean weight of trait $x^i$. The fitness of trait $y$ against trait $x$ is

$$G(y,x)=N^2\big(\lambda(x,y)\,\alpha(y,x)-\lambda(y,x)\,\alpha(x,y)\big),$$

and the payoff matrix has entries $a_{ij}=G(x^i,x^j)$ for $i,j=1,\dots,n$.

**Theorem.** For the limit equation without mutation, if the metapopulation is homogeneous and initially carries finitely many traits $x^1,\dots,x^n$ with mean weights $\bar w^i_t$, then
$$\frac{d\bar w^i_t}{dt} = \bar w^i_t \sum_{j=1}^n a_{ij}\,\bar w^j_t, \qquad a_{ij} = G(x^i,x^j), \qquad i=1,\dots,n,$$
$$G(y,x) = N^2\big(\lambda(x,y)\,\alpha(y,x) - \lambda(y,x)\,\alpha(x,y)\big),$$
a conservative replicator equation with antisymmetric payoff matrix ($a_{ji}=-a_{ij}$).

## Proof idea

In the two-trait comparison, demes of trait $x$ convert to $y$ at rate $N^2\lambda(x,y)\alpha(y,x)$ times the frequency of $y$ and convert back at the reverse rate, so the net flux is the antisymmetric fitness $G$. Antisymmetry preserves $\sum_i\bar w^i_t=1$.

## Sources

- A. Lambert, H. Leman, H. Morlon and J. Tchouanti, "Evolution of a trait distributed over a large fragmented population: propagation of chaos meets adaptive dynamics", Journal of Mathematical Biology 92 (2026), article 70, <https://doi.org/10.1007/s00285-026-02371-9>. Numbering as in the preprint arXiv:2503.13154v1, <https://arxiv.org/abs/2503.13154v1>: Corollary 5.1.
