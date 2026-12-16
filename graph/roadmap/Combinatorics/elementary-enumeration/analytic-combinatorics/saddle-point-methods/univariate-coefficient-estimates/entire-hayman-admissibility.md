# Hayman admissibility for entire functions

Let $G$ be entire and let $a,b$ be its Hayman auxiliary functions. Entire Hayman admissibility means that there is an $R_0>0$ with $G(r)>0$ real for $r>R_0$, and a real cutoff $\delta(r)\in(0,\pi)$ on that interval, with the following limits as $r\to+\infty$:

- Both $a(r)$ and $b(r)$ tend to $+\infty$.
- On $|\theta|\le\delta(r)$ the ratio $G(re^{i\theta})/(G(r)e^{i\theta a(r)-\theta^2 b(r)/2})$ tends to $1$ uniformly in the real angle $\theta$.
- On $\delta(r)\le|\theta|<\pi$, $\sqrt{b(r)}\,|G(re^{i\theta})|/G(r)$ tends to $0$ uniformly in $\theta$; this expression is used for the large radii where $b(r)>0$.

## Depends on

- [Hayman auxiliary function $A$](../../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/hayman-admissibility/hayman-auxiliary-a.md)
- [Hayman auxiliary function $B$](../../../../../Analysis/complex-analysis/entire-functions/growth-of-entire-functions/hayman-admissibility/hayman-auxiliary-b.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VIII.5.1, Definition VIII.1, p. 565, case $\rho=+\infty$; Eqs. (47)–(48), p. 564](https://ac.cs.princeton.edu/home/AC.pdf).
