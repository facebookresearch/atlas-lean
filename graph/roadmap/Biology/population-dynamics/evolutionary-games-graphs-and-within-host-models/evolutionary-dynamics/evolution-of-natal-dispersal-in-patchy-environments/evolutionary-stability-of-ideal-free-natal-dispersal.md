# Evolutionary stability of ideal free natal dispersal

**Competition model.** Two ecologically identical species with densities $u_i, v_i$ differ only in their natal dispersal matrices $(d_{ij})$ and $(D_{ij})$:

$$
\Delta u_i = s_i(u_i + v_i) \sum_j d_{ij} f_j(u_j + v_j) u_j - m_i(u_i + v_i) u_i, \qquad \Delta v_i = s_i(u_i + v_i) \sum_j D_{ij} f_j(u_j + v_j) v_j - m_i(u_i + v_i) v_i,
$$

under the assumptions of [Source–sink dichotomy for natal dispersal models](source-sink-dichotomy-for-natal-dispersal-models.md). When all patches are sources ($g_i(0) > 1$) with carrying capacities $u_i^*$, $(d_{ij})$ is an *ideal free dispersal strategy* if $\sum_j d_{ij} f_j(u_j^*) u_j^* = f_i(u_i^*) u_i^*$ for all $i$.

**Key inequality.** A nonnegative $n \times n$ matrix $A$ is line-sum-symmetric (each row sum equals the corresponding column sum) iff

$$
\sum_{i,j} a_{ij} \frac{x_i}{x_j} \ge \sum_{i,j} a_{ij} \quad \text{for all } x_1, \dots, x_n > 0,
$$

and for irreducible line-sum-symmetric $A$ equality holds iff all $x_i$ coincide.

**Theorem.** Items 1 and 2 assume (A1)–(A4), that $(D_{ij})$ satisfies (A1), and that $g_i(0) > 1$ for all $i$.

1. If $(d_{ij})$ is ideal free and $(D_{ij})$ is not, then, for the continuous-time model, $(u^*, 0)$ is globally asymptotically stable among nonnegative initial data with $u(0) \ne 0$, that is, with the ideal free population present in at least one patch at the start (otherwise $u$ stays zero): the ideal free strategy excludes every other strategy, and cannot be invaded.
2. If both are ideal free, the nonnegative equilibria are $(0,0)$ and the segment $\{(\alpha u^*, (1-\alpha) u^*) : 0 \le \alpha \le 1\}$; if $f_i$, $s_i$, $m_i$ are continuously differentiable with $f_i'(x) + s_i'(x) - m_i'(x) < 0$ for all $x \ge 0$ and $1 \le i \le n$ and the model is in continuous time, the set $E$ of these equilibria other than $(0,0)$, i.e. this segment, is an attractor, and every solution starting in its basin of attraction converges to a single point of $E$.
3. *(Sinks.)* Assume instead (A2)–(A4), that $(D_{ij})$ satisfies (A1), and that for some $k < n$, $g_i(0) > 1$ if and only if $1 \le i \le k$, and $g_i(0) < 1$ for some $i > k$. Let $u_i^* > 0$ be the unique solution of $g_i(u_i^*) = 1$ for $i \le k$ and $u_i^* = 0$ for $i > k$. A sedentary resident (no dispersal, $\Delta u_i = s_i f_i u_i - m_i u_i$ with total density as argument) competing against any species with dispersal matrix $(D_{ij})$ satisfying (A1) wins: $(u^*, 0)$ is globally asymptotically stable among positive initial data, because irreducible dispersal necessarily loses offspring to sinks. The corresponding statement for an ideal free resident is stated as a conjecture.

## Depends on

- [Source–sink dichotomy for natal dispersal models](source-sink-dichotomy-for-natal-dispersal-models.md)

## Expansion

At $(u^*, 0)$ a rare invader has growth rate zero: $(u^*, 0)$ is only neutrally stable, so linearization does not decide its stability. The proof applies the line-sum-symmetric inequality to the offspring-flow matrix $(d_{ij} f_j(u_j^*) u_j^*)$ of the ideal free resident twice: to show that the two-species system has no positive (coexistence) equilibrium (Lemma 5.1), and that the semi-trivial equilibrium $(0, v^*)$ of the invader alone is unstable whenever it exists (Lemma 5.2). With $(0,0)$, $(u^*,0)$ and $(0,v^*)$ the only nonnegative equilibria, the theory of strongly monotone (competitive) dynamical systems, available through the structure ensured by (A3), forces convergence to $(u^*, 0)$ in continuous time whenever $u(0) \ne 0$. Because dispersal and demography enter multiplicatively (dispersal acts on newborns), these results require new methods compared with models of lifelong (breeding) dispersal, where they enter additively.

## Sources

- R. S. Cantrell, C. Cosner, Y. Lou, S. J. Schreiber, "Evolution of natal dispersal in spatially heterogenous environments", arXiv:1608.08314 (2016): Definition 3.1 (ideal free dispersal strategy), Theorem 2 (line-sum-symmetric matrices), Theorems 3 and 4 (evolutionary stability and neutrality of ideal free strategies), Section 3.2 (Theorem 5 and Conjecture 1, sedentary residents in source–sink landscapes). <https://doi.org/10.48550/arXiv.1608.08314> Published version: Mathematical biosciences 283 (2017): 136-144, <https://doi.org/10.1016/j.mbs.2016.11.003>.
