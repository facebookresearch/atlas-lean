# Canonical form of odot-neg functions

This page is about $\odot$-$\neg$ functions. They are the multivalued analogue of Boolean AND-NOT functions: a strong conjunction of powers of variables, powers of negated variables and a constant. The page asks when such an expression can be normalised, whether the normal form is unique, and how large its exponents must be allowed to be.

**Setting.** Fix $m\ge1$ and $X_m=\{0,\tfrac1m,\dots,\tfrac{m-1}m,1\}$. On $X_m$ define $\neg x=1-x$ and $x\odot y=\max\{0,x+y-1\}$. The operation $\odot$ is associative and commutative, and $\bigodot_{k=1}^r a_k=\max\{0,\sum_ka_k-(r-1)\}$. For $p\in\mathbb N$, the power $x^p$ is the $p$-fold $\odot$ product of $x$, so $x^p=\max\{0,px-(p-1)\}$. A function $f:X_m^n\to X_m$ satisfies $f\equiv0$ when $f(x)=0$ for every $x\in X_m^n$.

**$\odot$-$\neg$ functions.** A function $f:X_m^n\to X_m$ is a $\odot$-$\neg$ function if $f(x)=\bigodot_{j\in A}x_j^{p_j}\odot\bigodot_{j\in B}\neg(x_j)^{q_j}\odot\frac cm$ with $A,B\subseteq\{1,\dots,n\}$, $c\in\{0,\dots,m\}$ and $p_j,q_j\in\mathbb N$.

**Theorem.** A $\odot$-$\neg$ function is either $\equiv0$ or can be written with disjoint $A,B$ and exponents capped at $c$:
$$f(x)=\bigodot_{j\in A}x_j^{\min\{p_j,c\}}\odot\bigodot_{j\in B}\neg(x_j)^{\min\{q_j,c\}}\odot\frac cm,$$
and this expression is unique; the bound $c$ on exponents is sharp.

## Expansion

In the canonical form, a $\odot$ product of literals equals $\max\{0,\sum_jp_jx_j+\sum_jq_j(1-x_j)+\frac cm-\sum_jp_j-\sum_jq_j\}$. An exponent above $c$ can never change whether this is positive, so capping at $c$ loses nothing, and different capped data give different functions.

## Sources

- J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher, "Beyond Boolean networks: new tools for the steady state analysis of multivalued networks", *SIAM Journal on Applied Dynamical Systems* 25(1) (2026), 77–107, Proposition 19 and Theorem 20 (Section 3), <https://doi.org/10.1137/24m1657249> (preprint arXiv:2404.16760).
