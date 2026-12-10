# Sedentary residents win in landscapes with sinks

A sedentary species, whose offspring stay in their natal patch, competes with an ecologically identical species whose offspring disperse. The landscape has both source patches and sink patches. The question is which of the two species persists.

**Model.** There are $n$ patches. Let $u_i$ and $v_i$ be the densities of the sedentary and the dispersing species in patch $i$, or the occupied fractions in patch occupancy models. The state space of each density is $\mathcal S = [0, \infty)$ for density models and $\mathcal S = [0, 1]$ for frequency models. Time is continuous, with $\Delta u_i = du_i/dt$, or discrete, with $\Delta u_i = u_i(t+1) - u_i(t)$. Adults in patch $j$ produce offspring at rate $f_j$. A fraction $D_{ij}$ of the dispersing species' offspring move to patch $i$, while all offspring of the sedentary species stay where they are born. A fraction $s_i$ of the offspring in patch $i$ survive, and adults in patch $i$ die at rate $m_i$. Each of $f_i, s_i, m_i$ is evaluated at the total density in its patch:

$$
\Delta u_i = s_i(u_i + v_i) f_i(u_i + v_i) u_i - m_i(u_i + v_i) u_i, \qquad \Delta v_i = s_i(u_i + v_i) \sum_j D_{ij} f_j(u_j + v_j) v_j - m_i(u_i + v_i) v_i.
$$

Here $g_i(x) = s_i(x) f_i(x) / m_i(x)$ is the lifetime number of surviving offspring of an individual that remains in patch $i$ at fixed local density $x$. Patch $i$ is a *source* if $g_i(0) > 1$ and a *sink* if $g_i(0) \le 1$. Initial data are *positive* when every component is positive. The assumptions, from [Source–sink dichotomy for natal dispersal models](source-sink-dichotomy-for-natal-dispersal-models.md), are:

- (A1) the dispersal matrix is nonnegative and column stochastic, so each column sums to one. It is irreducible in continuous time and primitive (some power of it is positive) in discrete time.
- (A2) $f_i, s_i : \mathcal S \to [0, \infty)$ are continuous, positive and non-increasing, and $m_i : \mathcal S \to [0, \infty)$ is continuous, positive and non-decreasing.
- (A3) $x f_i(x)$ is strictly increasing on $\mathcal S$. In discrete time, also $\frac{\partial}{\partial u_i}\big(s_i(u_i)\, d_{ii}\, f_i(u_i) + (1 - m_i(u_i))\, u_i\big) > 0$ for $u_i \in \mathcal S$ and $1 \le i \le n$, where $d_{ii}$ is the fraction of offspring that stay in patch $i$.
- (A4) $g_i$ is strictly decreasing on $\mathcal S$. Also $\lim_{x \to \infty} g_i(x) < 1$ for density models and $g_i(1) < 1$ for frequency models.

**Theorem.** Assume (A2)–(A4), that $(D_{ij})$ satisfies (A1), and that for some $k < n$, $g_i(0) > 1$ if and only if $1 \le i \le k$, and $g_i(0) < 1$ for some $i > k$. Let $u_i^* > 0$ be the unique solution of $g_i(u_i^*) = 1$ for $i \le k$ and $u_i^* = 0$ for $i > k$. A sedentary resident (no dispersal, $\Delta u_i = s_i f_i u_i - m_i u_i$ with total density as argument) competing against any species with dispersal matrix $(D_{ij})$ satisfying (A1) wins: $(u^*, 0)$ is globally asymptotically stable among positive initial data, because irreducible dispersal necessarily loses offspring to sinks.

**Remark.** The corresponding statement for an ideal free resident is stated as a conjecture. In that statement, the resident's dispersal matrix $(d_{ij})$ is ideal free on the source patches $1, \dots, k$, and $d_{ij} = 0$ whenever $i > k$ or $j > k$.

## Depends on

- [Source–sink dichotomy for natal dispersal models](source-sink-dichotomy-for-natal-dispersal-models.md)

## Proof depends on

None.

## Expansion

Because dispersal and demography enter multiplicatively (dispersal acts on newborns), these results require new methods compared with models of lifelong (breeding) dispersal, where they enter additively.

## Sources

- R. S. Cantrell, C. Cosner, Y. Lou, S. J. Schreiber, "Evolution of natal dispersal in spatially heterogenous environments", arXiv:1608.08314 (2016): Section 3.2, Theorem 5. <https://doi.org/10.48550/arXiv.1608.08314> Published version: Mathematical biosciences 283 (2017): 136-144, <https://doi.org/10.1016/j.mbs.2016.11.003>.
