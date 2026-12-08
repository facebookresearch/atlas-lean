# Finite equilibria of the SIS model

This page classifies the local type of the two finite equilibria of the SIS epidemic system, the disease-free state and the endemic state. Each one is a saddle, a node or a saddle-node, and the type depends on the parameters.

**Setting.** For a population of constant size $k>0$ with births $mk$, per-capita death rate $m$, infectivity $b$ and recovery rate $c$, the susceptible–infected–susceptible (SIS) model is the quadratic planar system

$$\dot x=-bxy-mx+cy+mk,\qquad \dot y=bxy-(m+c)y,$$

with $x$ the susceptible and $y$ the infected part of the population. It is studied for $bm\neq0$. Its finite equilibria are the disease-free state $q=(k,0)$ and the state $p=\big(\tfrac{m+c}{b},\,k-\tfrac{m+c}{b}\big)$. The state $p$ is endemic (positive $y$) exactly when $(bk-m-c)/b>0$, that is, when $bk>m+c$ for $b>0$ and when $bk<m+c$ for $b<0$.

At an equilibrium, let $\delta$ and $\tau$ be the determinant and the trace of the Jacobian matrix of the system. The equilibrium is a saddle if $\delta<0$. It is a node if $\delta>0$ and $\tau^2-4\delta\ge0$. It is semi-hyperbolic if $\delta=0$ and $\tau\neq0$. A saddle-node is an isolated equilibrium whose neighbourhood is the union of two hyperbolic sectors and one parabolic sector.

**Proposition.** Let $bm\neq0$. If $m>0$ and $m>bk-c$, or $m<0$ and $m<bk-c$, then $p$ is a saddle and $q$ a node. If $m>0$ and $m<bk-c$, or $m<0$ and $m>bk-c$, then $p$ is a node and $q$ a saddle. If $m=bk-c$, then $p=q$ is a semi-hyperbolic saddle-node.

For the biologically relevant case $m>0$, the condition $bk>m+c$, i.e. $\mathcal R_0=bk/(m+c)>1$, is exactly the condition under which the endemic state $p$ is the node and the disease-free state $q$ is a saddle. At $\mathcal R_0=1$ the two equilibria merge into a saddle-node (a transcritical exchange of stability).

## Expansion

At $q$, translated to the origin, the Jacobian has determinant $\delta=-(bk-c-m)m$ and trace $\tau=bk-c-2m$, and $\tau^2-4\delta=(c-bk)^2\ge0$. So $q$ is a saddle when $\delta<0$ and a node when $\delta>0$. The same computation at $p$ gives the opposite sign of $\delta$. When $\delta=0$ but $\tau\ne0$, the center-manifold reduction (the classical theorem on semi-hyperbolic points) shows a saddle-node.

## Sources

- Regilene D. S. Oliveira, Alex C. Rezende, "Global phase portraits of a SIS model", arXiv:1205.6015 (2012), Proposition 3.1, <https://doi.org/10.48550/arXiv.1205.6015>.
