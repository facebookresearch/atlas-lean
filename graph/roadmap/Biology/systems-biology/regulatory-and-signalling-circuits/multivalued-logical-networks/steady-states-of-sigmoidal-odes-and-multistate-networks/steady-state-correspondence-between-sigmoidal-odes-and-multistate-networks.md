# Steady-state correspondence between sigmoidal ODEs and multistate networks

**Setting.** A continuous model is an ODE $\bar x'=D(\bar f(\bar x)-\bar x)$ with $D$ a positive diagonal matrix and $\bar f:[0,1]^N\to[0,1]^N$ continuous; a multistate (multivalued, finite dynamical) network is a map $f:\mathcal{S}\to\mathcal{S}$, $\mathcal{S}=\prod_{j=1}^N\{0,1,\dots,m_j\}$, iterated as $x(t+1)=f(x(t))$. For each $j$ fix thresholds $0<k^j_1<\dots<k^j_{m_j}<1$ and associate to the level $\ell$ the interval $[\ell]=]k^j_\ell,k^j_{\ell+1}[$ (with $[0]=[0,k^j_1[$ and $[m_j]=]k^j_{m_j},1]$); for $x\in\mathcal{S}$ the **region** is $[x]=[x_1]\times\dots\times[x_N]\subseteq[0,1]^N$.

Let $(\bar f^n)$ be a family of continuous maps $[0,1]^N\to[0,1]^N$, indexed by a vector $n$ of exponents in $\mathbb{N}^M$, with "$n$ large enough" and all limits taken as every component of $n$ tends to infinity, and let $f$ be a multistate network. Consider

1. $\bar f^n\to L_x$ uniformly on compact subsets of $[x]$, for some point $L_x\in[f(x)]$, for every $x\in\mathcal{S}$;
2. each $\bar f^n$ is differentiable on $[0,1]^N$, and the derivatives of $\bar f^n$ within $[0,1]^N$ tend to $0$ uniformly on compact subsets of $[x]$, for every $x\in\mathcal{S}$.

For each $x\in\mathcal{S}$ choose a convex compact $K_x\subseteq[x]$ such that $L_x$ is an interior point of $K_{f(x)}$ relative to $[0,1]^N$, and set $K=\bigcup_x K_x$. If (1) holds then, for $n$ large enough, the ODE $\bar x'=D(\bar f^n(\bar x)-\bar x)$ has a steady state in $K_x$ if and only if $x$ is a fixed point of $f$, and every ODE steady state $\bar x^n\in K_x$ satisfies $\bar x^n\to L_x$. If (2) also holds then, for $n$ large enough, each such ODE steady state is unique in $K_x$ and asymptotically stable relative to $[0,1]^N$ (Lyapunov stable and attracting for solutions that stay in $[0,1]^N$ for all $t\ge 0$), so the steady states of the ODE in $K$ correspond one to one with the fixed points of $f$.

Under (1), for every $\epsilon>0$ there is a cover $K'=\bigcup_x K'_x$ chosen as above with Lebesgue measure $\mu([0,1]^N\setminus K')\le\epsilon$ for which the conclusions above hold (the one-to-one correspondence when (2) also holds) and, for all $\delta>0$ and $n$ large enough, every steady state in $[0,1]^N$ not in $K'$ is within $\delta$ of the threshold hyperplanes.

## Sources

- Alan Veliz-Cuba, Joseph Arthur, Laura Hochstetler, Victoria Klomps and Erikka Korpi, "On the Relationship of Steady States of Continuous and Discrete Models Arising from Biology", *Bulletin of Mathematical Biology* 74 (2012), 2779–2792, <https://doi.org/10.1007/s11538-012-9778-1>. Preprint version: arXiv:1109.5197 (2011), <https://doi.org/10.48550/arXiv.1109.5197>.
- Locators in the article above: Theorem 3.4 and Corollary 3.6.
