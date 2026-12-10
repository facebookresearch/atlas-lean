# Positive feedback vertex set bound on steady states of sigmoidal ODEs

**Setting.** A continuous model is an ODE $\bar x'=D(\bar f(\bar x)-\bar x)$ with $D$ a positive diagonal matrix and $\bar f:[0,1]^N\to[0,1]^N$ continuous; a multistate (multivalued, finite dynamical) network is a map $f:\mathcal{S}\to\mathcal{S}$, $\mathcal{S}=\prod_{j=1}^N\{0,1,\dots,m_j\}$, iterated as $x(t+1)=f(x(t))$. For each $j$ fix thresholds $0<k^j_1<\dots<k^j_{m_j}<1$ and associate to the level $\ell$ the interval $[\ell]=]k^j_\ell,k^j_{\ell+1}[$ (with $[0]=[0,k^j_1[$ and $[m_j]=]k^j_{m_j},1]$); for $x\in\mathcal{S}$ the **region** is $[x]=[x_1]\times\dots\times[x_N]\subseteq[0,1]^N$.

The **wiring diagram** has vertices $1,\dots,N$ and signed edges $j\to i$: a positive edge if raising $x_j$ by one level raises $f_i$ at some state ($f_i(x+e_j)>f_i(x)$ for some $x$ with $x_j<m_j$), and a negative edge if raising $x_j$ by one level lowers $f_i$ at some state. A dependence that is not monotone therefore gives both a positive and a negative edge $j\to i$; for monotone $f_i$ this is the usual sign of the dependence. A **positive feedback loop** is a directed cycle using an even number of negative edges, and a **positive feedback vertex set** (PFVS) is a set $P$ of vertices meeting every positive feedback loop.

**Theorem (discrete bound; Veliz-Cuba et al., Theorem 4.1, due to Aracena for Boolean and Richard for multivalued networks).** If $P$ is a PFVS of the wiring diagram of $f$, then $f$ has at most $\prod_{i\in P}(m_i+1)$ fixed points; in the Boolean case at most $2^{|P|}$.

**Theorem (continuous bound; Veliz-Cuba et al., Theorem 4.2).** Under both conditions of the steady-state correspondence theorem (uniform convergence of $\bar f^n$ on compact subsets of each region $[x]$ to a point of $[f(x)]$, and uniform convergence of the Jacobians $(\bar f^n)'$ to $0$ there), for $n$ large enough the number of steady states in $K$ of $\bar x'=D(\bar f^n(\bar x)-\bar x)$ is at most $\prod_{i\in P}(m_i+1)$, where $P$ is a PFVS of the wiring diagram, and the exceptional set $[0,1]^N\setminus K$ can be made of arbitrarily small Lebesgue measure.

The source's Theorem 4.2 prints "Under the assumptions of Theorem 3.4 and for $n$ large enough, the number of steady states in $K$ of $\bar x'=D(\bar f^n(\bar x)-\bar x)$ is at most $\prod_{i\in P}(m_i+1)$". This page reads them as both conditions of Theorem 3.4.

For example, a nine-variable Hill-type network whose positive loops all pass through a single node has at most $2$ steady states (all stable) in $K$ for large Hill exponents.

## Expansion

- Check (derived, not stated in the source) that under the first condition of Theorem 3.4 alone the bound fails.

## Depends on

- [Steady-state correspondence between sigmoidal ODEs and multistate networks](steady-state-correspondence-between-sigmoidal-odes-and-multistate-networks.md)

## Sources

- Alan Veliz-Cuba, Joseph Arthur, Laura Hochstetler, Victoria Klomps and Erikka Korpi, "On the Relationship of Steady States of Continuous and Discrete Models Arising from Biology", *Bulletin of Mathematical Biology* 74 (2012), 2779–2792, <https://doi.org/10.1007/s11538-012-9778-1>. Preprint version: arXiv:1109.5197 (2011), <https://doi.org/10.48550/arXiv.1109.5197>.
- Adrien Richard, "Positive circuits and maximal number of fixed points in discrete dynamical systems", *Discrete Applied Mathematics* 157 (2009), 3281–3288, Definitions 4, 6–8 and Remark 3 (Remark 4 for the union without thresholds), read as the author's copy, <https://webusers.i3s.unice.fr/~richard/PUBLICATIONS/JOURNALS/2009_MaxFP_DAM.pdf>.
