# Deterministic limit of two-scale selection

This page concerns a ball-and-urn model of a population in which selection acts in opposite directions within groups and between groups. It asks what the empirical distribution of group compositions does when the number of groups and the group size both grow, with time measured in units of the individual-level selection strength.

**Model.** A population has $m$ groups of $n$ individuals each, of two types: type I (favored at the individual level) and type G (favored at the group level). Within a group, type I individuals reproduce at rate $1+s$ and type G at rate $1$, $s\ge0$; each birth replaces a uniformly chosen member of the same group. A group whose type-G fraction is $k/n$ replicates at rate $w(1+r\,k/n)$, $w>0$, $r\ge0$, and its identical copy replaces a uniformly chosen group. If $X^i_t$ is the number of type-G individuals in group $i$, the state is the empirical measure

$$
\mu^{m,n}_t=\frac1m\sum_{i=1}^m\delta_{X^i_t/n}\in\mathcal P(\{0,\tfrac1n,\dots,1\}).
$$

Here $\delta_y$ is the unit point mass at $y$, and $\mathcal P(S)$ is the set of probability measures on a set $S$. For a fixed $T>0$, $D([0,T],E)$ is the set of càdlàg paths on $[0,T]$ with values in $E$, so $t\mapsto\mu^{m,n}_t$ is an element of $D([0,T],\mathcal P([0,1]))$. The initial positions $X^1_0/n,\dots,X^m_0/n$ (the particles) are drawn from a common law $\mu^{m,n}_0\in\mathcal P(\{0,\tfrac1n,\dots,1\})$, and $\mu_0\in\mathcal P([0,1])$ is a probability measure on $[0,1]$. By $m,n\to\infty$ is meant a sequence $(m_k,n_k)$ along which both $m_k$ and $n_k$ tend to infinity. For a test function $f$ and a measure $\mu$ on $[0,1]$, $\langle f,\mu\rangle=\int_0^1 f\,d\mu$. $C^1([0,1])$ is the set of continuously differentiable functions on $[0,1]$, $f'$ is the derivative of $f$, and $x$ inside $\langle\cdot,\mu\rangle$ denotes the identity function on $[0,1]$.

**Theorem.** Suppose the initial particle positions are i.i.d. with law $\mu^{m,n}_0\to\mu_0\in\mathcal P([0,1])$. Speed up time by the factor $s$ and set $\lambda=wr/s$. As $m,n\to\infty$, $\mu^{m,n}_t\to\mu_t$ weakly in $D([0,T],\mathcal P([0,1]))$, where $\mu_t$ is the unique solution of

$$
\frac{d}{dt}\langle f,\mu_t\rangle=-\langle x(1-x)f',\mu_t\rangle+\lambda\big[\langle xf,\mu_t\rangle-\langle f,\mu_t\rangle\langle x,\mu_t\rangle\big]
$$

for every positive $f\in C^1([0,1])$, with $\langle f,\mu\rangle=\int_0^1 f\,d\mu$.

## Expansion

The generator decomposes $\langle f,\mu^{m,n}_t\rangle$ into a finite-variation part and a martingale whose quadratic variation is $O(1/m)$, so the martingale vanishes in the limit. Under time speed-up by $s$, the within-group Moran drift becomes the transport term $-x(1-x)f'$ (the diffusive part is $O(1/(ns))$), and group replication at relative rate $wr/s$ gives the replicator term. Tightness of $\langle f,\mu^{m,n}_t\rangle$ and uniqueness of the limiting equation identify the limit.

## Sources

- Shishi Luo and Jonathan C. Mattingly, *Scaling limits of a model for selection at two scales*, arXiv:1507.00397 (2015), Theorem 1. <https://doi.org/10.48550/arXiv.1507.00397>. Published version: Nonlinearity 30(4) (2017), 1682–1707, <https://doi.org/10.1088/1361-6544/aa5499>; the locator refers to the arXiv version.
