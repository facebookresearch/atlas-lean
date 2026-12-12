# Pawula Theorem on Kramers–Moyal Truncation

If one even Kramers–Moyal coefficient of a Markov process vanishes, then all coefficients of order three and higher vanish; hence a Kramers–Moyal expansion of a genuine transition probability stops after the second term or has infinitely many nonzero terms.

Let $X$ be a real-valued Markov process with transition probability $P(dx',t+\tau\mid x,t)$. Fix $(x,t)$ and assume that for every integer $n\ge 1$ and all sufficiently small $\tau>0$ the moments $\int(x'-x)^n\,P(dx',t+\tau\mid x,t)$ are finite and the Kramers–Moyal coefficients

$$
M_n(x,t)=\lim_{\tau\downarrow 0}\frac{1}{\tau}\int_{\mathbb{R}}(x'-x)^n\,P(dx',t+\tau\mid x,t)
$$

exist as finite real numbers. The formal Kramers–Moyal forward expansion is $\partial_tp=\sum_{n\ge 1}\frac{(-\partial_x)^n}{n!}\bigl[M_n\,p\bigr]$.

Theorem.

1. $M_{2r}(x,t)\ge 0$ for every $r\ge 1$, and $M_{j+l}(x,t)^2\le M_{2j}(x,t)\,M_{2l}(x,t)$ for all integers $j,l\ge 1$.
2. If $M_{2r}(x,t)=0$ for some $r\ge 1$, then $M_n(x,t)=0$ for every $n\ge 3$.
3. Consequently either $M_n(x,t)=0$ for all $n\ge 3$, or $M_{2r}(x,t)>0$ for every $r\ge 1$, so that infinitely many coefficients are nonzero. In particular, no Markov transition probability has Kramers–Moyal coefficients with $M_N(x,t)\ne 0$ for some $N\ge 3$ and $M_n(x,t)=0$ for all $n>N$: a finite truncation of order $N\ge 3$ cannot be the exact Kramers–Moyal expansion of a Markov process.

## Context

Pawula's theorem justifies the special status of the Fokker–Planck equation among finite truncations of the master equation: higher finite truncations are not forward equations of any Markov process and in general produce negative probability densities. It governs systematic expansions of master equations in reaction kinetics, such as the van Kampen system-size expansion.

## Depends on

None.

## Proof depends on

None.

## Expansion

For item 1, the Cauchy–Schwarz inequality applied to $(x'-x)^j$ and $(x'-x)^l$ under the probability measure $P(dx',t+\tau\mid x,t)$ gives $\bigl(\int(x'-x)^{j+l}dP\bigr)^2\le\int(x'-x)^{2j}dP\int(x'-x)^{2l}dP$; dividing by $\tau^2$ and letting $\tau\downarrow 0$ gives the inequality, and nonnegativity of even moments is immediate. For item 2, choosing $j=r$ and any $l\ge 1$ gives $M_{r+l}=0$ for all $l\ge 1$, so $M_n=0$ for $n\ge r+1$; if $r\le 2$ this covers all $n\ge 3$, and if $r\ge 3$ then $2r-2\ge r+1$, so $M_{2(r-1)}=0$ and induction on $r$ descends to $r=2$. Item 3 is the contrapositive of item 2. Prerequisites are only the Cauchy–Schwarz inequality for integrals against a probability measure, limits of products, and induction; the analytic content lies in the existence of all moments.

## Sources

- R. F. Pawula, Approximation of the linear Boltzmann equation by the Fokker–Planck equation, Phys. Rev. 162 (1967) 186–188. [doi:10.1103/physrev.162.186](https://doi.org/10.1103/physrev.162.186)
