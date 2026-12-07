# Neutrality of ideal free natal dispersal

Two ecologically identical species compete in a patchy landscape where every patch is a source. They differ only in how their offspring disperse right after birth. The question is what the equilibria and the long-run dynamics are when both species disperse in an ideal free way.

**Competition model.** There are $n$ patches. Let $u_i$ and $v_i$ be the densities of the two species in patch $i$, or the occupied fractions in patch occupancy models. The state space of each density is $\mathcal S = [0, \infty)$ for density models and $\mathcal S = [0, 1]$ for frequency models. Time is continuous, with $\Delta u_i = du_i/dt$, or discrete, with $\Delta u_i = u_i(t+1) - u_i(t)$. Adults in patch $j$ produce offspring at rate $f_j$. A fraction $d_{ij}$ (first species) or $D_{ij}$ (second species) of these offspring disperse to patch $i$. A fraction $s_i$ of the offspring that arrive in patch $i$ survive, and adults in patch $i$ die at rate $m_i$. Each of $f_i, s_i, m_i$ is evaluated at the total density in its patch. The two species are ecologically identical and differ only in their natal dispersal matrices $(d_{ij})$ and $(D_{ij})$:

$$
\Delta u_i = s_i(u_i + v_i) \sum_j d_{ij} f_j(u_j + v_j) u_j - m_i(u_i + v_i) u_i, \qquad \Delta v_i = s_i(u_i + v_i) \sum_j D_{ij} f_j(u_j + v_j) v_j - m_i(u_i + v_i) v_i,
$$

under the assumptions of [Source–sink dichotomy for natal dispersal models](source-sink-dichotomy-for-natal-dispersal-models.md). Here $g_i(x) = s_i(x) f_i(x) / m_i(x)$ is the lifetime number of surviving offspring of an individual that remains in patch $i$ at fixed local density $x$. The assumptions are:

- (A1) the dispersal matrix is nonnegative and column stochastic, so each column sums to one. It is irreducible in continuous time and primitive (some power of it is positive) in discrete time.
- (A2) $f_i, s_i : \mathcal S \to [0, \infty)$ are continuous, positive and non-increasing, and $m_i : \mathcal S \to [0, \infty)$ is continuous, positive and non-decreasing.
- (A3) $x f_i(x)$ is strictly increasing on $\mathcal S$. In discrete time, also $\frac{\partial}{\partial u_i}\big(s_i(u_i)\, d_{ii}\, f_i(u_i) + (1 - m_i(u_i))\, u_i\big) > 0$ for $u_i \in \mathcal S$ and $1 \le i \le n$.
- (A4) $g_i$ is strictly decreasing on $\mathcal S$. Also $\lim_{x \to \infty} g_i(x) < 1$ for density models and $g_i(1) < 1$ for frequency models.

**Ideal free dispersal.** Suppose all patches are sources, so $g_i(0) > 1$. Each patch then has a carrying capacity $u_i^*$, the unique $u_i^* > 0$ with $g_i(u_i^*) = 1$, and $u^* = (u_1^*, \dots, u_n^*)$. Then $(d_{ij})$ is an *ideal free dispersal strategy* if $\sum_j d_{ij} f_j(u_j^*) u_j^* = f_i(u_i^*) u_i^*$ for all $i$. The same definition applies to $(D_{ij})$.

**Attractors.** The $\omega$-limit set $\omega(K)$ of a compact set $K \subset \mathcal S^{2n}$ is the closure of $\bigcap_{T \ge 1} \bigcup_{t \ge T} \{(u(t), v(t)) : (u(0), v(0)) \in K\}$. A compact set $A \subset \mathcal S^{2n}$ is an *attractor* if it has a compact neighbourhood $K$ with $\omega(K) = A$. Its *basin of attraction* is the set of points $(u, v) \in \mathcal S^{2n}$ with $\omega(\{(u, v)\}) \subset A$. Primes denote derivatives, for example $f_i'$.

**Theorem.** Assume (A1)–(A4), that $(D_{ij})$ satisfies (A1), and that $g_i(0) > 1$ for all $i$. Consider the two strategies $(d_{ij})$ and $(D_{ij})$. If both are ideal free, the nonnegative equilibria are $(0,0)$ and the segment $\{(\alpha u^*, (1-\alpha) u^*) : 0 \le \alpha \le 1\}$. Suppose also that $f_i$, $s_i$, $m_i$ are continuously differentiable with $f_i'(x) + s_i'(x) - m_i'(x) < 0$ for all $x \ge 0$ and $1 \le i \le n$. For the discrete-time model, suppose in addition that $\frac{\partial}{\partial x}\big(s_i(x+y)\,d_{ii}\,f_i(x+y)\,x + (1 - m_i(x+y))\,x\big) > 0$ for all $x, y \ge 0$ and $1 \le i \le n$. Then the set $E$ of these equilibria other than $(0,0)$, i.e. this segment, is an attractor, and every solution starting in its basin of attraction converges to a single point of $E$.

## Depends on

- [Source–sink dichotomy for natal dispersal models](source-sink-dichotomy-for-natal-dispersal-models.md)

## Proof depends on

None.

## Expansion

Because dispersal and demography enter multiplicatively (dispersal acts on newborns), these results require new methods compared with models of lifelong (breeding) dispersal, where they enter additively.

## Sources

- R. S. Cantrell, C. Cosner, Y. Lou, S. J. Schreiber, "Evolution of natal dispersal in spatially heterogenous environments", arXiv:1608.08314 (2016): Theorem 4. <https://doi.org/10.48550/arXiv.1608.08314> Published version: Mathematical biosciences 283 (2017): 136-144, <https://doi.org/10.1016/j.mbs.2016.11.003>.
