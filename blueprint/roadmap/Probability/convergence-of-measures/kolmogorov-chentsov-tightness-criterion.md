# Kolmogorov–Chentsov tightness criterion in $C([0,T])$

Let $T>0$ and, for each $n$, let $X^n=(X^n_t)_{t\in[0,T]}$ be a real process with continuous paths, so that its law is a Borel probability measure on $C([0,T])$ with the uniform norm. Suppose that

1. the laws of $X^n_0$, $n\ge1$, are tight;
2. there are constants $\alpha,\beta,C>0$ such that for all $n$ and all $s,t\in[0,T]$

$$\mathbb E\,\bigl\lvert X^n_t-X^n_s\bigr\rvert^{\alpha}\le C\,\lvert t-s\rvert^{1+\beta}.$$

Then the laws of $X^n$, $n\ge1$, are tight in $C([0,T])$.

## Proof

Write $\mu_n$ for the law of $X^n$. All the events below are sets of paths in $C([0,T])$; the processes need not live on the same probability space.

**Control all dyadic edges.** Fix $0<\gamma<\beta/\alpha$. At level $j\ge0$ put $t_{j,k}=Tk2^{-j}$ for $0\le k\le 2^j$. For $K>0$, let $G_K$ be the set of paths $x$ for which every edge at every level satisfies

$$|x(t_{j,k+1})-x(t_{j,k})|\le K2^{-j\gamma},\qquad 0\le k<2^j.$$

This is a countable intersection of closed sets, since evaluations are continuous. For each edge, Markov's inequality applied to the nonnegative $\alpha$th power bounds the probability of violating the inequality by $C(T2^{-j})^{1+\beta}/(K2^{-j\gamma})^\alpha$. Summing over the $2^j$ edges and then over all levels gives

$$\sup_n\mu_n(G_K^c)\le \frac{CT^{1+\beta}}{K^\alpha}\sum_{j=0}^\infty 2^{-j(\beta-\alpha\gamma)}=\frac{A}{K^\alpha},\qquad A=\frac{CT^{1+\beta}}{1-2^{-(\beta-\alpha\gamma)}}.$$

No independence is used. This estimate works for $0<\alpha<1$ as well: it uses no triangle inequality for an $L^\alpha$ norm.

**Pass from the grid to the whole path.** For $x\in G_K$, set $f(u)=x(Tu)$ on $[0,1]$ and extend $f$ constantly past each endpoint. Its unit-interval dyadic increments satisfy the deterministic chaining bound's hypotheses with $D=K>0$, even if some or all increments vanish. Thus for dyadic $q,r\in[0,1]$,

$$|f(q)-f(r)|\le B_\gamma K|q-r|^\gamma,\qquad B_\gamma=4+\frac{2\cdot2^{-\gamma}}{1-2^{-\gamma}}.$$

For any $s,t\in[0,T]$, take dyadics tending to $s/T$ and $t/T$ inside $[0,1]$ (both endpoints are themselves dyadic). Continuity of this path and of the power on $[0,\infty)$ yields

$$|x(t)-x(s)|\le B_\gamma K\bigl(|t-s|/T\bigr)^\gamma.$$

In particular, write $w(x,\delta)=\sup_{|t-s|\le\delta}|x(t)-x(s)|$ with $s,t\in[0,T]$. This is continuous in $x$, since changing $x$ by at most $h$ in uniform norm changes $w$ by at most $2h$. For $\eta>0$ and $0<\delta\le T$, choose $K=(\eta/(2B_\gamma))(T/\delta)^\gamma$. On $G_K$ we have $w(x,\delta)\le\eta/2<\eta$, so even for the closed threshold,

$$\sup_n\mu_n\{x:w(x,\delta)\ge\eta\}\le A(2B_\gamma/\eta)^\alpha(\delta/T)^{\alpha\gamma}\ \longrightarrow\ 0\qquad(\delta\downarrow0).$$

**One compact set for every law.** Given $\varepsilon>0$, initial tightness gives $M<\infty$ with $\sup_n\mu_n\{x:|x(0)|>M\}<\varepsilon/2$. Choose $K>0$ so that $A/K^\alpha<\varepsilon/2$, and set

$$\mathcal K=\{x\in C([0,T]): |x(0)|\le M,\quad |x(t)-x(s)|\le B_\gamma K(|t-s|/T)^\gamma\ \text{for all }s,t\in[0,T]\}.$$

The inequalities pass to uniform limits, so $\mathcal K$ is closed. Taking $s=0$ gives $\|x\|_\infty\le M+B_\gamma K$, and the common modulus $B_\gamma K(\delta/T)^\gamma$ gives equicontinuity. By Arzelà–Ascoli on the compact interval, $\mathcal K$ is relatively compact and hence compact. It contains $G_K\cap\{x:|x(0)|\le M\}$, so $\sup_n\mu_n(\mathcal K^c)<\varepsilon$. The set depends on $\varepsilon$, not on $n$.

## Why both controls matter

The constant paths $x_n(t)=n$ have zero increments, but their point masses are not tight: the values at zero of paths in a compact set form a bounded set. Conversely, the triangular spikes $x_n(t)=\max\{0,1-|nt/T-1|\}$, $n\ge2$, all start at zero and reach one at $T/n$. No equicontinuous family contains all of them, so no compact set carries even half the mass of every point law. On $[0,T/n]$ the proposed uniform increment bound would require $1\le C(T/n)^{1+\beta}$ for every $n$.

## Depends on

- [Tight family of probability measures](tightness-of-probability-measures/is-tight-family.md)

## Proof depends on

- [Deterministic chaining on the dyadic rationals](../stochastic-calculus/kolmogorov-continuity-theorem/dyadic-holder-of-increment-bound.md)

## Expansion

Pinpoint the passages in the cited editions supporting the two steps: dyadic increment control and the compactness criterion for laws on continuous path space. Distinguish a continuity or modification result for one process from a criterion uniform over a family of laws.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer, 1991, Chapter 2, Section 4.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999, Chapter 2.
