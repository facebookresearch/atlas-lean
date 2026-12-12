# Coclite–Garavello–Piccoli flux-maximizing Riemann solver at a junction

At a junction with $n$ incoming and $m$ outgoing roads and a traffic distribution matrix satisfying condition (C), which forces $n \le m$, maximizing the total incoming flux subject to the distribution rule gives a unique admissible centered solution of every Riemann problem.

Let $J$ be a junction of a road network with incoming roads $I_1, \dots, I_n$ and outgoing roads $I_{n+1}, \dots, I_{n+m}$, carrying one flux $f$ that is smooth and strictly concave on $[0, 1]$ with $f'' \le -c < 0$, $f(0) = f(1) = 0$ and maximum point $\sigma$; let $D$, $S$, $T_{\mathrm{in}}$ and $T_{\mathrm{out}}$ be its demand, supply and trace sets. Let $A = (\alpha_{ji})_{j = n+1, \dots, n+m;\ i = 1, \dots, n}$ be a **traffic distribution matrix**: $0 < \alpha_{ji} < 1$ and $\sum_{j=n+1}^{n+m} \alpha_{ji} = 1$ for every $i$. A family $\rho = (\rho_1, \dots, \rho_{n+m})$ with $\rho_l(t, \cdot)$ of bounded variation for every $t \ge 0$ is an **admissible weak solution at $J$** if (i) it is a weak solution at $J$; (ii) $f(\rho_j(\cdot, a_j^+)) = \sum_{i=1}^{n} \alpha_{ji}\, f(\rho_i(\cdot, b_i^-))$ for every $j$; and (iii) $\sum_{i=1}^{n} f(\rho_i(\cdot, b_i^-))$ is maximal subject to (ii).

**Condition (C).** Let $e_1, \dots, e_n$ be the canonical basis of $\mathbb{R}^n$ and, for $V \subset \mathbb{R}^n$, let $V^\perp$ be its orthogonal. Set $H_i = e_i^\perp$ for $i = 1, \dots, n$ and $H_j = \alpha_j^\perp$ with $\alpha_j = (\alpha_{j1}, \dots, \alpha_{jn})$ for $j = n+1, \dots, n+m$. Let $K$ be the set of index tuples $k = (k_1, \dots, k_\ell)$ with $1 \le \ell \le n - 1$ and $k_1 < \dots < k_\ell$ in $\{1, \dots, n+m\}$, and set $H_k = \bigcap_{h=1}^{\ell} H_{k_h}$. Condition (C) requires $\mathbf{1} = (1, \dots, 1) \notin H_k^\perp$ for every $k \in K$. It holds vacuously when $n = 1$ and it forces $m \ge n$.

**Theorem.** Under condition (C), for all constant data $\rho_{1,0}, \dots, \rho_{n+m,0} \in [0, 1]$ there exists a unique admissible centered weak solution at $J$ with $\rho_l(0, \cdot) \equiv \rho_{l,0}$. Moreover there is a unique $(\hat{\rho}_1, \dots, \hat{\rho}_{n+m})$ with $\hat{\rho}_i \in T_{\mathrm{in}}(\rho_{i,0})$ for $i \le n$ and $\hat{\rho}_j \in T_{\mathrm{out}}(\rho_{j,0})$ for $j > n$ such that, on each road, the solution is the classical Riemann solution joining $\rho_{i,0}$ to $\hat{\rho}_i$ (incoming) or $\hat{\rho}_j$ to $\rho_{j,0}$ (outgoing). The incoming fluxes $(f(\hat{\rho}_1), \dots, f(\hat{\rho}_n))$ form the unique maximizer of $\gamma_1 + \dots + \gamma_n$ over

$$
\Omega = \Bigl\{\gamma \in \prod_{i=1}^{n} [0, D(\rho_{i,0})] : \sum_{i=1}^{n} \alpha_{ji}\, \gamma_i \le S(\rho_{j,0}) \text{ for } j = n+1, \dots, n+m\Bigr\},
$$

and $f(\hat{\rho}_j) = \sum_{i=1}^{n} \alpha_{ji}\, f(\hat{\rho}_i)$ for every outgoing road $j$.

## Depends on

- [Demand and supply functions for a concave fundamental diagram](demand-and-supply-functions-for-concave-flux.md)
- [Road network and weak solution at a junction](road-network-and-weak-entropy-solution-at-junction.md)
- [Riemann solution for the concave LWR conservation law](../macroscopic-traffic-flow-pdes/lwr-riemann-problem-shocks-and-rarefactions.md)

## Proof depends on

- [Demand and supply functions for a concave fundamental diagram](demand-and-supply-functions-for-concave-flux.md)
- [Road network and weak solution at a junction](road-network-and-weak-entropy-solution-at-junction.md)
- [Riemann solution for the concave LWR conservation law](../macroscopic-traffic-flow-pdes/lwr-riemann-problem-shocks-and-rarefactions.md)

## Sources

- [G. M. Coclite, M. Garavello, and B. Piccoli, Traffic flow on a road network, *SIAM J. Math. Anal.* 36 (2005), 1862–1886](https://doi.org/10.1137/S0036141004402683), Section 1 (rules (A)–(B), eq. (1.3)), Definition 2.1, Section 3 (Definition 3.1, condition (C), Remark 3.1, Theorem 3.1 with eqs. (3.10)–(3.15) and its proof) (numbering of the authors' copy).
- [A. Bressan, S. Čanić, M. Garavello, M. Herty, and B. Piccoli, Flows on networks: recent results and perspectives, *EMS Surv. Math. Sci.* 1 (2014), 47–111](https://doi.org/10.4171/EMSS/2), Section 3.1, eqs. (14)–(15) and the statement that the Riemann problem at the node then admits a unique solution.
