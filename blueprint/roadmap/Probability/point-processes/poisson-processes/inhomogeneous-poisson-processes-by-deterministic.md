# Inhomogeneous Poisson processes by a deterministic time change

Let $N$ be a rate-one Poisson process. For a nonnegative locally integrable function $\lambda$ on $[0,\infty)$, put $\Lambda(t)=\int_0^t\lambda(u)\,du$ and $M_t=N_{\Lambda(t)}$. Then $M_0=0$ almost surely, the paths of $M$ are almost surely nondecreasing, and its consecutive increments are independent, with

$$
M_t-M_s\sim\operatorname{Poisson}\bigl(\Lambda(t)-\Lambda(s)\bigr),\qquad 0\le s\le t.
$$

These are the counting-process properties of an inhomogeneous Poisson process of intensity $\lambda$.

## Depends on

- [Poisson process](is-poisson-process.md)

## Proof

Last–Penrose, §3.1, Definition 3.1, gives Poisson counts with parameter $\nu(B)$ for measurable sets $B$, and independent counts on pairwise disjoint sets. Here $\nu(du)=\lambda(u)\,du$, so the parameter on $(s,t]$ is $\Lambda(t)-\Lambda(s)$.

In the arrival-time construction, the generalized inverse in Last–Penrose is

$$
g(u)=\inf\{v\ge0:\Lambda(v)\ge u\},\qquad \inf\varnothing=+\infty,\quad u>0.
$$

In the proof of Proposition A.31 (p. 258), Last–Penrose use the equivalence $g(u)\le t$ if and only if $u\le\Lambda(t)$. In Proposition 7.3, equation (7.6), they retain exactly the arrivals with $g(u)<\infty$.

## Background

- [Independent Poisson increments of the counting process](has-law-count-increments.md) describes the homogeneous exponential-waiting-time construction.

For constant intensity $\lambda\equiv r$, the increment mean is $r(t-s)$. If $\lambda$ is constant with value $\lambda_k$ on each interval $I_k$ of a piecewise-constant partition, it is $\sum_k\lambda_k\,|I_k\cap(s,t]|$, where $|\cdot|$ denotes length.

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2018), [author version of 21 August 2017](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf), §7.1, Proposition 7.3 and equations (7.5)–(7.6), pp. 60–61, with Theorem 5.1 (the mapping theorem), pp. 38–39. Apply that construction to the locally finite measure $\lambda(u)\,du$.
- J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), Chapter 4, for homogeneous Poisson counts.
