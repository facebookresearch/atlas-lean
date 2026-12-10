# Stochastic invasion of a host dormancy trait

This page concerns the individual-based model of two host types and a lytic virus, started from a persistent epidemic of the resident type with a single active host of a second type that can become dormant on virus contact. It asks with what probability, and how fast, the second type invades.

**Model.** Two host types compete in a logistic chemostat-like population with virions (type 3). Type 1 hosts are active ($1a$) or infected ($1i$); type 2 hosts are active ($2a$), dormant ($2d$) or infected ($2i$). Active hosts of type $j$ reproduce at rate $\lambda_j$ and die at rate $\mu_1 + C(n_1 + n_2)$, with $0 < \mu_1 < \lambda_2 < \lambda_1$ (dormancy carries a reproductive cost). A virion contacts an active host at rate $D$; for type 1 this always gives infection, while for type 2 a fraction $q$ of contacts instead triggers dormancy (the virion being lost only in the infecting contacts). Infected cells recover at rate $r$ or lyse at rate $v$, releasing $m$ virions; dormant cells resuscitate at rate $\sigma$ and die at rate $\kappa\mu_1$; virions decay at rate $\mu_3$. The individual-based Markov chain $\mathbf{N}^K$, rescaled by the carrying capacity $K$, converges to

$$\begin{aligned}
\dot n_{1a} &= n_{1a}(\lambda_1 - \mu_1 - C(n_1+n_2) - Dn_3) + r n_{1i}, & \dot n_{1i} &= D n_3 n_{1a} - (r+v)n_{1i},\\
\dot n_{2a} &= n_{2a}(\lambda_2 - \mu_1 - C(n_1+n_2) - Dn_3) + r n_{2i} + \sigma n_{2d}, & \dot n_{2d} &= qDn_3 n_{2a} - (\kappa\mu_1 + \sigma)n_{2d},\\
\dot n_{2i} &= (1-q)Dn_3 n_{2a} - (r+v)n_{2i}, & \dot n_3 &= -Dn_3 n_{1a} - (1-q)Dn_3 n_{2a} + mv(n_{1i}+n_{2i}) - \mu_3 n_3.
\end{aligned}$$

Here $N^K_j$ and $n_j$ for $j \in \{1a,1i,2a,2d,2i,3\}$ are the rescaled sub-population sizes and densities, $n_1 = n_{1a}+n_{1i}$ and $n_2 = n_{2a}+n_{2d}+n_{2i}$.

**Persistent epidemic.** Without type 2, a coordinatewise positive equilibrium $(n_{1a}^*, n_{1i}^*, n_3^*)$ (persistent virus epidemic) exists iff $mv > r + v$ and $\bar n_{1a} = (\lambda_1 - \mu_1)/C > n_{1a}^* = \mu_3(r+v)/\big(D(mv - (r+v))\big)$. The instability condition of [Linear stability condition for dormancy invasion](linear-stability-condition-for-dormancy-invasion.md) is

$$\lambda_1 - \lambda_2 < \frac{qDn_3^*(v\sigma - r\kappa\mu_1)}{(r+v)(\kappa\mu_1 + \sigma)}. \qquad (\ast)$$

**Linearised branching process.** The three-type branching process (active, dormant, infected) that linearises type 2 at the resident equilibrium has state $(k,l,n)$ (numbers of active, dormant and infected type-2 individuals) and jumps $(k,l,n)\to(k+1,l,n)$ at rate $k\lambda_2$, $(k-1,l,n)$ at rate $k(\mu_1+C(n_{1a}^*+n_{1i}^*))$, $(k-1,l,n+1)$ at rate $(1-q)Dkn_3^*$, $(k-1,l+1,n)$ at rate $qDkn_3^*$, $(k+1,l-1,n)$ at rate $\sigma l$, $(k,l-1,n)$ at rate $\kappa\mu_1 l$, $(k+1,l,n-1)$ at rate $rn$ and $(k,l,n-1)$ at rate $vn$. Writing $c^* = \mu_1 + C(n_{1a}^*+n_{1i}^*)$, its extinction-probability equations in $(s_{2a}, s_{2d}, s_{2i})$ are

$$\begin{aligned}
0 &= \lambda_2 s_{2a}^2 + c^* + qDn_3^* s_{2d} + (1-q)Dn_3^* s_{2i} - (\lambda_2 + c^* + Dn_3^*)s_{2a},\\
0 &= \sigma s_{2a} + \kappa\mu_1 - (\kappa\mu_1+\sigma)s_{2d},\\
0 &= r s_{2a} + v - (r+v)s_{2i},
\end{aligned}$$

and its linearised mean matrix is

$$J^* = \begin{pmatrix} \lambda_2-\mu_1-C(n_{1a}^*+n_{1i}^*)-Dn_3^* & qDn_3^* & (1-q)Dn_3^* \\ \sigma & -\kappa\mu_1-\sigma & 0 \\ r & 0 & -r-v \end{pmatrix}.$$

**Theorem.** Assume $r\kappa\mu_1 \ne v\sigma$, that the persistent-epidemic equilibrium is asymptotically stable for the type-1–virus subsystem, and that equality does not hold in $(\ast)$ (in the critical case the linearised branching process is critical and the result is not proved). Start $\mathbf{N}^K$ from one active type-2 individual ($N^K_{2a}(0)=1/K$, $N^K_{2d}(0)=N^K_{2i}(0)=0$) and resident densities $(N^K_{1a}(0),N^K_{1i}(0),N^K_3(0))\in(\frac1K\mathbb N)^3$ converging in probability to $(n_{1a}^*,n_{1i}^*,n_3^*)$. Let $T_\beta=\inf\{t\ge0: N^K_j(t)>\beta \text{ for all six sub-populations } j\}$ and let $T_0^2$ be the extinction time of type 2 ($2a$, $2d$ and $2i$ together). For all sufficiently small $\beta > 0$, $\mathbb P(T_\beta<T_0^2)\to 1 - s_{2a}$ as $K \to \infty$, where $s_{2a}$ is the first coordinate of the smallest positive solution of the extinction-probability equations of the three-type branching process (active, dormant, infected) that linearises type 2 at the resident equilibrium. $s_{2a} \in (0,1]$, and $s_{2a} < 1$ exactly under the instability condition $(\ast)$; then, conditional on $\{T_\beta<T_0^2\}$, $T_\beta/\log K \to 1/\lambda^*$ in probability, with $\lambda^* > 0$ the leading eigenvalue of the linearised mean matrix $J^*$. In both cases, conditional on $\{T_0^2<T_\beta\}$, $T_0^2/\log K \to 0$ in probability.

## Proof sketch

Near the resident equilibrium, rare type-2 individuals evolve as a three-type branching process with virion density frozen at $n_3^*$. The three-phase invasion argument (branching approximation, deterministic transit, and the coupled extinction time) gives the $\log K$ asymptotics.

## Sources

- Jochen Blath and András Tóbiás, "Emergence of microbial host dormancy during a persistent virus epidemic", *Journal of Mathematical Biology* 92 (2026), 60, <https://doi.org/10.1007/s00285-026-02372-8>. Preprint version: arXiv:2504.04943 (2025), Section 3, Theorem 3.1, <https://doi.org/10.48550/arXiv.2504.04943>.
