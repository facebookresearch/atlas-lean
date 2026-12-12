# Groeneveld Alternating-Sign Theorem for Repulsive Potentials

For a nonnegative pair potential the Mayer cluster coefficients alternate in sign and obey a tree bound, so the activity series of the pressure converges for $|z|<1/(eC(\beta))$ and its first singularity lies on the negative real axis.

Let $d\ge1$, $\beta>0$, and let $\phi:\mathbb{R}^d\to[0,+\infty]$ be even and measurable. Put $f(x)=e^{-\beta\phi(x)}-1\in[-1,0]$ and assume

$$
C(\beta)=\int_{\mathbb{R}^d}|f(x)|\,dx\in(0,\infty).
$$

Let $\mathcal C_l$ be the set of connected simple graphs on $\{1,\dots,l\}$. Define $b_1=1$ and, for $l\ge2$, with $x_1=0$,

$$
b_l=\frac{1}{l!}\int_{(\mathbb{R}^d)^{l-1}}\sum_{G\in\mathcal C_l}\prod_{\{i,j\}\in G}f(x_i-x_j)\,dx_2\cdots dx_l .
$$

**Theorem.** For every $l\ge1$,

$$
(-1)^{l-1}b_l\ge0\qquad\text{and}\qquad |b_l|\le\frac{l^{l-2}}{l!}\,C(\beta)^{l-1}.
$$

Hence the power series $P(z)=\sum_{l\ge1}b_lz^l$ has radius of convergence $R\ge1/(e\,C(\beta))$, and if $R<\infty$ then $z=-R$ is a singular point of the function defined by $P$.

## Context

The theorem shows that for purely repulsive gases, such as hard spheres, the low-density expansion of the pressure is controlled by a singularity at negative activity rather than by a physical phase transition. It is the classical starting point of rigorous Mayer-expansion convergence theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

Group the connected graphs by Penrose's partition scheme: each spanning tree $T$ determines an interval of connected graphs in the edge-inclusion order, and the sum over that interval factors as $\prod_{e\in T}f_e\prod_{e\in E(T)}(1+f_e)$ for an explicit edge set $E(T)$. Since $-1\le f\le0$, each tree contribution has sign $(-1)^{l-1}$ and modulus at most $\prod_{e\in T}|f_e|$; integrating and using Cayley's count $l^{l-2}$ of labelled trees gives both claims. Stirling's formula gives the radius bound, and Pringsheim's theorem applied to $P(-w)=-\sum|b_l|w^l$ places the singularity at $z=-R$. Prerequisites include the Penrose partition of connected graphs, Cayley's formula, and the Vivanti-Pringsheim theorem.

## Sources

- [J. Groeneveld, Two theorems on classical many-particle systems, Phys. Lett. 3 (1962) 50-51](https://doi.org/10.1016/0031-9163%2862%2990198-1)
