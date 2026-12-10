# Fisher's log-series under immigration

This page describes the species abundance counts, at a fixed time, of a neutral island community that starts empty. Immigrants of new species arrive at a constant rate, and individuals have i.i.d. lifetimes of arbitrary law and give birth at a constant rate.

**Model.** Individuals have i.i.d. lifetimes with an arbitrary law $\Lambda/\lambda$ on $(0,\infty]$ (lifetime measure $\Lambda$ of mass $\lambda$) and, while alive, give birth at constant rate $\lambda$; offspring inherit the parent's species. The descendance of one individual is a homogeneous binary Crump–Mode–Jagers process (a splitting tree), generally not Markov. Starting from an empty island, immigrants of entirely new species arrive at the times of a Poisson process of rate $\mu$. Let $\psi(a)=a-\int_{(0,\infty]}(1-e^{-ar})\,\Lambda(dr)$ for $a\ge0$, and let $W$ be the scale function, the non-decreasing function with $W(0)=1$ and $\int_0^\infty e^{-ax}W(x)\,dx=1/\psi(a)$ for $a$ large; given that it is not extinct, the size at time $t$ of a population founded by one newborn individual at time $0$ is geometric with success probability $1/W(t)$. Let $I_t(k)$ be the number of species represented by exactly $k$ individuals at time $t$ ($I_t(0)$: immigrant families with no living descendant) and $\gamma=\mu/\lambda$. Here $\mathbb E$ denotes expectation and $\ln$ the natural logarithm.

**Theorem.** For every $t>0$ the variables $I_t(0),I_t(1),I_t(2),\dots$ are independent Poisson random variables with
$$\mathbb E\,I_t(k)=\frac{\gamma}{k}\Bigl(1-\frac1{W(t)}\Bigr)^k\quad(k\ge1),\qquad \mathbb E\,I_t(0)=\mu t-\gamma\ln W(t).$$
Thus the abundance distribution at any time is Fisher's log-series with parameter $\alpha_t=1-1/W(t)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The number of immigrants by time $t$ is $\mathrm{Poisson}(\mu t)$ and, given their number, their arrival times are i.i.d. uniform on $[0,t]$; their families evolve independently. Hence the family sizes form a Poisson-randomized multinomial sample, which makes the counts $I_t(k)$ independent Poisson with means $\mu t\,P(Z_t=k)$, where $Z_t$ is the size at time $t$ of a family founded at a uniform time in $[0,t]$. The key computation, via the representation of a splitting tree's population size through its Lévy-process contour (geometric conditional sizes with parameter $1/W(s)$), gives

$$P(Z_t=k)=\frac1{\lambda kt}\Bigl(1-\frac1{W(t)}\Bigr)^k\ (k\ge1),\qquad P(Z_t=0)=1-\frac{\ln W(t)}{\lambda t},$$

using $\frac{d}{ds}\ln W(s)$ to integrate the geometric weights over $s\in[0,t]$.

## Sources

- Amaury Lambert, "Species abundance distributions in neutral models with immigration or mutation and general lifetimes", arXiv (2010); Journal of Mathematical Biology 63 (2011). Section 4, Theorem 4.1. <https://doi.org/10.48550/arXiv.1009.0118>. Published version: Journal of Mathematical Biology 63(1) (2011), 57–72, <https://doi.org/10.1007/s00285-010-0361-9>; the locator refers to the arXiv version.
