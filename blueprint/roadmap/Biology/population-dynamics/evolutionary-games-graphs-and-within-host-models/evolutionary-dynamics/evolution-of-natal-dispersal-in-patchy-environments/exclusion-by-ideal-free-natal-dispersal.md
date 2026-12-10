# Exclusion by ideal free natal dispersal

Two ecologically identical species compete in a patchy landscape where every patch is a source. They differ only in how their offspring disperse right after birth. The question is what happens when one species disperses in an ideal free way and the other does not.

**Competition model.** There are $n$ patches. Let $u_i$ and $v_i$ be the densities of the two species in patch $i$, or the occupied fractions in patch occupancy models. The state space of each density is $\mathcal S = [0, \infty)$ for density models and $\mathcal S = [0, 1]$ for frequency models. Time is continuous, with $\Delta u_i = du_i/dt$, or discrete, with $\Delta u_i = u_i(t+1) - u_i(t)$. Adults in patch $j$ produce offspring at rate $f_j$. A fraction $d_{ij}$ (first species) or $D_{ij}$ (second species) of these offspring disperse to patch $i$. A fraction $s_i$ of the offspring that arrive in patch $i$ survive, and adults in patch $i$ die at rate $m_i$. Each of $f_i, s_i, m_i$ is evaluated at the total density in its patch. The two species are ecologically identical and differ only in their natal dispersal matrices $(d_{ij})$ and $(D_{ij})$:

$$
\Delta u_i = s_i(u_i + v_i) \sum_j d_{ij} f_j(u_j + v_j) u_j - m_i(u_i + v_i) u_i, \qquad \Delta v_i = s_i(u_i + v_i) \sum_j D_{ij} f_j(u_j + v_j) v_j - m_i(u_i + v_i) v_i,
$$

under the assumptions of [Source–sink dichotomy for natal dispersal models](source-sink-dichotomy-for-natal-dispersal-models.md). Here $u = (u_1, \dots, u_n)$, $v = (v_1, \dots, v_n)$, and $g_i(x) = s_i(x) f_i(x) / m_i(x)$ is the lifetime number of surviving offspring of an individual that remains in patch $i$ at fixed local density $x$. The assumptions are:

- (A1) the dispersal matrix is nonnegative and column stochastic, so each column sums to one. It is irreducible in continuous time and primitive (some power of it is positive) in discrete time.
- (A2) $f_i, s_i : \mathcal S \to [0, \infty)$ are continuous, positive and non-increasing, and $m_i : \mathcal S \to [0, \infty)$ is continuous, positive and non-decreasing.
- (A3) $x f_i(x)$ is strictly increasing on $\mathcal S$. In discrete time, also $\frac{\partial}{\partial u_i}\big(s_i(u_i)\, d_{ii}\, f_i(u_i) + (1 - m_i(u_i))\, u_i\big) > 0$ for $u_i \in \mathcal S$ and $1 \le i \le n$.
- (A4) $g_i$ is strictly decreasing on $\mathcal S$. Also $\lim_{x \to \infty} g_i(x) < 1$ for density models and $g_i(1) < 1$ for frequency models.

**Ideal free dispersal.** Suppose all patches are sources, so $g_i(0) > 1$. Each patch then has a carrying capacity $u_i^*$, the unique $u_i^* > 0$ with $g_i(u_i^*) = 1$, and $u^* = (u_1^*, \dots, u_n^*)$. Then $(d_{ij})$ is an *ideal free dispersal strategy* if $\sum_j d_{ij} f_j(u_j^*) u_j^* = f_i(u_i^*) u_i^*$ for all $i$. It is not ideal free if this equation fails for some $i$.

**Stability.** The equilibrium $(u^*, 0)$ is the state where the first species is at $u^*$ and the second species is absent. It is *globally asymptotically stable* among a set of initial data if it is stable and every solution that starts in that set converges to it.

**Theorem.** Assume (A1)–(A4), that $(D_{ij})$ satisfies (A1), and that $g_i(0) > 1$ for all $i$. If $(d_{ij})$ is ideal free and $(D_{ij})$ is not, then $(u^*, 0)$ is globally asymptotically stable among nonnegative, not identically zero initial data, that is, among initial data $(u(0), v(0))$ with all components nonnegative and with $u(0)$ not identically zero: the ideal free strategy excludes every other strategy, and cannot be invaded.

## Depends on

- [Source–sink dichotomy for natal dispersal models](source-sink-dichotomy-for-natal-dispersal-models.md)

## Proof depends on

None.

## Expansion

At $(u^*, 0)$ a rare invader has growth rate zero: $(u^*, 0)$ is only neutrally stable, so linearization does not decide its stability. The proof applies the line-sum-symmetric inequality to the offspring-flow matrix $(d_{ij} f_j(u_j^*) u_j^*)$ of the ideal free resident twice: to show that the two-species system has no positive (coexistence) equilibrium (Lemma 5.1), and that the semi-trivial equilibrium $(0, v^*)$ of the invader alone is unstable whenever it exists (Lemma 5.2). With $(0,0)$, $(u^*,0)$ and $(0,v^*)$ the only nonnegative equilibria, the theory of strongly monotone (competitive) dynamical systems, available through the structure ensured by (A3), forces convergence to $(u^*, 0)$. Because dispersal and demography enter multiplicatively (dispersal acts on newborns), these results require new methods compared with models of lifelong (breeding) dispersal, where they enter additively.

## Sources

- R. S. Cantrell, C. Cosner, Y. Lou, S. J. Schreiber, "Evolution of natal dispersal in spatially heterogenous environments", arXiv:1608.08314 (2016): Theorem 3. <https://doi.org/10.48550/arXiv.1608.08314> Published version: Mathematical biosciences 283 (2017): 136-144, <https://doi.org/10.1016/j.mbs.2016.11.003>.
