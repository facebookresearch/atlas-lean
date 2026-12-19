# Asimow-Roth Theorem on Rigidity of Generic Frameworks

At a regular placement whose joints affinely span the space, and in particular at every generic placement, a bar-joint framework is rigid exactly when it is infinitesimally rigid, so rigidity in $\mathbb{R}^d$ is a property of the graph alone.

Let $d\ge 1$ and let $G=(V,E)$ be a finite simple graph with $n=|V|\ge d+1$; let $K$ be the complete graph on $V$. The edge function $f_G:(\mathbb{R}^d)^V\to\mathbb{R}^E$ is $f_G(p)=(\|p(u)-p(v)\|^2)_{uv\in E}$; its Jacobian at $p$ is $2R_G(p)$, where $R_G(p)$ is the rigidity matrix. The framework $(G,p)$ is rigid if there is a neighborhood $U$ of $p$ with $f_G^{-1}(f_G(p))\cap U=f_K^{-1}(f_K(p))\cap U$, and infinitesimally rigid if $\ker R_G(p)=\ker R_K(p)$. The placement $p$ is a regular point of $f_G$ if $\operatorname{rank}R_G(p)=\max_{q}\operatorname{rank}R_G(q)$, and it is generic if its $dn$ coordinates are algebraically independent over $\mathbb{Q}$.

**Theorem.** Let $p(V)$ affinely span $\mathbb{R}^d$.

1. If $(G,p)$ is infinitesimally rigid, then $p$ is a regular point of $f_G$ and $(G,p)$ is rigid.
2. If $p$ is a regular point of $f_G$, then the following are equivalent: $(G,p)$ is rigid; $(G,p)$ is infinitesimally rigid; $\operatorname{rank}R_G(p)=dn-\binom{d+1}{2}$.
3. Every generic placement is a regular point of $f_G$ and affinely spans $\mathbb{R}^d$. Hence either every generic framework $(G,p)$ is rigid or none is, and $G$ is generically rigid if and only if $\max_q\operatorname{rank}R_G(q)=dn-\binom{d+1}{2}$.

## Context

This theorem justifies replacing the nonlinear question of whether a framework can flex by a rank computation on the rigidity matrix at a random placement. It is the foundation of combinatorial rigidity theory and of rank-based rigidity tests for molecular frameworks.

## Depends on

None.

## Proof depends on

None.

## Expansion

When $p(V)$ affinely spans $\mathbb{R}^d$, $\ker R_K(p)$ is the $\binom{d+1}{2}$-dimensional space of trivial motions, and $\binom{d+1}{2}$ is a lower bound for $\dim\ker R_G(q)$ at every $q$, so infinitesimal rigidity gives maximal rank and hence regularity. At a regular point the rank is locally constant, so by the constant rank theorem $f_G^{-1}(f_G(p))$ is near $p$ a manifold of dimension $dn-\operatorname{rank}R_G(p)$ containing the orbit of $p$ under the Euclidean group, which has dimension $\binom{d+1}{2}$; rigidity holds exactly when these dimensions agree. Generic points are regular because the locus of submaximal rank is a proper algebraic subset defined over $\mathbb{Q}$, and they affinely span because affine dependence is likewise a rational polynomial condition. Needed sub-lemmas: the constant rank theorem, the orbit dimension of the Euclidean group at affinely spanning configurations, the bound on the rank of rigidity matrices at arbitrary configurations, and Zariski-openness of maximal rank.

## Sources

- [L. Asimow, B. Roth, The rigidity of graphs, Transactions of the American Mathematical Society 245 (1978) 279-289](https://doi.org/10.1090/S0002-9947-1978-0511410-9)
