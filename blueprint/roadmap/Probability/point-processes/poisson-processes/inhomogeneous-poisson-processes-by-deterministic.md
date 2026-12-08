# Inhomogeneous Poisson processes by a deterministic time change

Let $N$ be a rate-one Poisson process. For a nonnegative locally integrable function $\lambda$ on $[0,\infty)$, put $\Lambda(t)=\int_0^t\lambda(u)\,du$ and $M_t=N_{\Lambda(t)}$. Then $M_0=0$ almost surely, the paths of $M$ are almost surely nondecreasing, and its consecutive increments are independent, with

$$
M_t-M_s\sim\operatorname{Poisson}\bigl(\Lambda(t)-\Lambda(s)\bigr),\qquad 0\le s\le t.
$$

These are the counting-process properties of an inhomogeneous Poisson process of intensity $\lambda$.

## Depends on

- [Poisson process](is-poisson-process.md)

## Proof

The cumulative intensity $\Lambda$ is finite at each finite time, is continuous by local integrability, starts at zero and is nondecreasing by nonnegativity. Composing with $\Lambda$ therefore preserves the almost-sure nondecreasing paths and initial value. For any finite increasing sequence of calendar times, its images form a nondecreasing sequence of times for $N$. Delete repetitions when applying independent increments to $N$: each deleted interval corresponds to a constant-zero increment, and inserting these constants preserves independence. The rate-one increment law gives the parameter $\Lambda(t)-\Lambda(s)$; when $\Lambda(s)=\Lambda(t)$ this is the Poisson law concentrated at zero. Strict increase and unboundedness of $\Lambda$ are not needed.

In the arrival-time construction, the generalized inverse in Last–Penrose is

$$
g(u)=\inf\{v\ge0:\Lambda(v)\ge u\},\qquad \inf\varnothing=+\infty,\quad u>0.
$$

For finite $t$, $g(u)\le t$ exactly when $u\le\Lambda(t)$: a nonempty level set contains its infimum by continuity, and monotonicity keeps the clock above that level thereafter. Thus counting transformed arrivals by time $t$ is the same as counting original arrivals by time $\Lambda(t)$. The convention $g(u)=+\infty$ discards arrivals at levels the clock never reaches.

## Background

- [Independent Poisson increments of the counting process](has-law-count-increments.md) describes the homogeneous exponential-waiting-time construction.

For constant intensity $\lambda\equiv r$, the increment mean is $r(t-s)$. If $\lambda$ is constant with value $\lambda_k$ on each interval $I_k$ of a piecewise-constant partition, it is $\sum_k\lambda_k\,|I_k\cap(s,t]|$, where $|\cdot|$ denotes length.

## Sources

- G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press (2018), [author version of 21 August 2017](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf), §7.1, Proposition 7.3 and equations (7.5)–(7.6), pp. 60–61, with Theorem 5.1 (the mapping theorem), pp. 38–39. Apply that construction to the locally finite measure $\lambda(u)\,du$.
- J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), Chapter 4, for homogeneous Poisson counts.
