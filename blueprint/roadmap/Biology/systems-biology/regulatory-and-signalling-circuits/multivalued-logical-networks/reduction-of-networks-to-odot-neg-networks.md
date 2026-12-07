# Reduction of networks to odot-neg networks

This page is about networks $F:X_m^{n_1}\to X_m^{n_1}$ of multivalued update functions. It asks whether such a network can be rewritten as a network made only of $\odot$-$\neg$ functions by adding auxiliary variables. It also asks how many variables this needs, and how the fixed points of the two networks relate.

**Setting.** Fix $m\ge1$ and $X_m=\{0,\tfrac1m,\dots,\tfrac{m-1}m,1\}$. On $X_m$ define $\neg x=1-x$ and $x\odot y=\max\{0,x+y-1\}$. The power $x^p$ is the $p$-fold $\odot$ product of $x$. A function $f:X_m^n\to X_m$ is a $\odot$-$\neg$ function if $f(x)=\bigodot_{j\in A}x_j^{p_j}\odot\bigodot_{j\in B}\neg(x_j)^{q_j}\odot\frac cm$ with $A,B\subseteq\{1,\dots,n\}$, $c\in\{0,\dots,m\}$ and $p_j,q_j\in\mathbb N$. Its factors are the terms of this $\odot$ product. A network is a map $F=(f_1,\dots,f_{n_1}):X_m^{n_1}\to X_m^{n_1}$. A fixed point of $F$ is an $x$ with $F(x)=x$. A network consists of $\odot$-$\neg$ functions when every coordinate function is one.

**Depth and auxiliary variables.** Write each $f_i$ in terms of $\odot$, $\neg$ and constant functions. While this expression contains a subexpression $\neg(h)$ with $h$ a $\odot$-$\neg$ function with two or more factors, add a new variable $u_k$, replace $h$ by $u_k$, and give $u_k$ the update function $\overline f_{u_k}=h$. The new variables of all $f_i$ are numbered consecutively $u_1,u_2,\dots$. The depth $\mu(f_i)$ is the number of variables added for $f_i$, $\overline f_i$ is the final expression, and $\mu(F)=\sum_{i=1}^{n_1}\mu(f_i)$. The network $\overline F:X_m^{n_2}\to X_m^{n_2}$ has the coordinate functions $\overline f_i$ and $\overline f_{u_k}$, so $n_2-n_1$ is the number of auxiliary variables. The map $U=(U_1,\dots,U_{n_2-n_1}):X_m^{n_1}\to X_m^{n_2-n_1}$ is defined recursively by $U_1(x)=\overline f_{u_1}(x)$ and $U_k(x)=\overline f_{u_k}(x,U_1(x),\dots,U_{k-1}(x))$ for $2\le k\le n_2-n_1$. Further, $(\mathrm{Id},U)(x)=(x,U(x))$, where $\mathrm{Id}$ is the identity of $X_m^{n_1}$. The map $\pi:X_m^{n_2}\to X_m^{n_1}$, $\pi(x,y)=x$, is the projection to the first $n_1$ coordinates.

**Theorem.** Every network $F:X_m^{n_1}\to X_m^{n_1}$ can be extended by at most $\mu(F)$ auxiliary variables $U$ to a network $\overline F:X_m^{n_2}\to X_m^{n_2}$ consisting of $\odot$-$\neg$ functions, with $\pi\circ\overline F\circ(\mathrm{Id},U)=F$, and the fixed points of $F$ correspond bijectively to those of $\overline F$ by projection to the first $n_1$ coordinates.

## Expansion

The reduction introduces one new variable for each non-$\odot$-$\neg$ subexpression, defined recursively so that it agrees with that subexpression at fixed points.

## Sources

- J. García Galofre, M. Pérez Millán, A. Galarza Rial, R. Laubenbacher, "Beyond Boolean networks: new tools for the steady state analysis of multivalued networks", *SIAM Journal on Applied Dynamical Systems* 25(1) (2026), 77–107, Theorem 26 (Section 3), <https://doi.org/10.1137/24m1657249> (preprint arXiv:2404.16760).
