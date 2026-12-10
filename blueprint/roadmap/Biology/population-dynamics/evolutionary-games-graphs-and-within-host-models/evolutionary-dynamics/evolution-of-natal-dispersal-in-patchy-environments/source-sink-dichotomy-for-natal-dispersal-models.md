# Source–sink dichotomy for natal dispersal models

**Model.** Finitely many patches $i$ with real densities (or occupancy frequencies) $u_i$, a real matrix $(d_{ij})$ and real functions $f_i, s_i, m_i \colon \mathbb{R} \to \mathbb{R}$. Individuals disperse only right after birth (natal dispersal):

$$
\Delta u_i = s_i(u_i) \sum_j d_{ij} f_j(u_j) u_j - m_i(u_i) u_i,
$$

with $\Delta u_i = du_i/dt$ in continuous time and $\Delta u_i = u_i(t+1) - u_i(t)$ in discrete time, so that in both times $u^*$ is an equilibrium exactly when the right-hand side vanishes at $u^*$ for every $i$. Here $f_j$ is fecundity, $d_{ij}$ the fraction of offspring from patch $j$ that settle in patch $i$, $s_i$ settlement survival and $m_i$ mortality. The patch fitness is

$$
g_i(x) = \frac{s_i(x) f_i(x)}{m_i(x)},
$$

with division by $0$ read as $0$, so that $g_i(x) = 0$ when $m_i(x) = 0$.

**Theorem (dichotomy).**

1. Suppose that every column of $(d_{ij})$ sums to $1$: $\sum_i d_{ij} = 1$ for every $j$. Let $u^*$ be an equilibrium with $u_i^* > 0$, $s_i(u_i^*) \ge 0$ and $m_i(u_i^*) > 0$ for every $i$. Then either $g_i(u_i^*) = 1$ for every $i$, or there are patches $i, j$ with $g_i(u_i^*) < 1$ and $g_j(u_j^*) > 1$.
2. Let $u^*$ satisfy $g_i(u_i^*) = 1$ for every $i$. Then $u^*$ is an equilibrium if and only if the *ideal free* balance condition $\sum_j d_{ij} f_j(u_j^*) u_j^* = f_i(u_i^*) u_i^*$ holds for every $i$.

## Remarks

**The source's claims beyond the statement above.** Cantrell, Cosner, Lou and Schreiber work on the state space $\mathbb{S}^n$, where "$\mathbb{S}=\mathbb{R}_+$ for the population density models and $\mathbb{S}=[0,1]$ for the population frequency models" (arXiv:1608.08314v2, Section 2.1), under the assumptions

> **(A1)** Matrix $(d_{ij})$ is non-negative, column stochastic, and irreducible in the continuous time case and primitive in the discrete time case.
>
> **(A2)** $f_i, s_i: \mathbb{S} \to \mathbb{R}_{+}$ are continuous, positive, non-increasing functions, and $m_i: \mathbb{S}\to \mathbb{R}_{+}$ is continuous, positive, non-decreasing.
>
> **(A3)** $u_if_i(u_i): \mathbb{S}_{+}\to \mathbb{R}_{+}$ is strictly increasing. [...] In the discrete-time case, we require the stronger hypothesis that $\frac{\partial}{\partial u_i}\left(s_i(u_i) d_{ii}f_i(u_i)+(1-m_i(u_i))u_i\right) >0$ for $u_i \in \mathbb{S}, i=1,2,\dots, n$.
>
> **(A4)** $g_i$ is strictly decreasing on $\mathbb{S}$ and $\lim_{u_i\to\infty} g_i(u_i)<1$ for the population density models and $g_i(1)<1$ for the population frequency models.
>
> [...] If $g_i(0)>1$, individuals do replace themselves and patch $i$ is called a *source patch*. [...] If $g_i(0)\le 1$, individuals at best just replace themselves and patch $i$ is called *sink patch*.

— Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.1.

> **Theorem 1.** Suppose that (A1)-(A4) hold and $u^*$ is a positive equilibrium for (2.1). Then either (i) $g_i(u_i^*)=1$ for all $i$, or (ii) there exist $i$ and $j$ such that $g_i(u_i^*)<1$ and $g_j(u_j^*)>1$.

— Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.2, Theorem 1.

> Assume there are only source patches i.e. $g_i(0)>1$ for all $i$. For these landscapes, for each $i$, there is a unique $u_i^*>0$, the *carrying capacity* of patch $i$, such that $g_i(u_i^*)=1$. [...]
>
> **Lemma 3.1.** Assume $g_i(0)>1$ for all $i$. If $g_i(u_i^*)=1$ for all $i$, then $u^*$ is an equilibrium of (2.1) if and only if $\sum_{j=1}^n d_{ij} f_j(u_j^*)u_j^*=f_i(u_i^*) u_i^*$ for all $i$.

— Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 3.1, Lemma 3.1.

## Expansion

For item 1, write $f_i, s_i, m_i, g_i$ for their values at $u_i^*$. The equation of patch $i$ at equilibrium is $s_i \sum_j d_{ij} f_j u_j^* = m_i u_i^*$; as $m_i u_i^* > 0$, it forces $s_i > 0$, and dividing by $s_i$ gives $\frac{m_i u_i^*}{s_i} (g_i - 1) = f_i u_i^* - \sum_j d_{ij} f_j u_j^*$. Summing over $i$ and using the column sums, total offspring produced equals total offspring settled, so $\sum_i \frac{m_i u_i^*}{s_i} (g_i - 1) = 0$, a sum with positive weights; hence either every $g_i = 1$ or the $g_i - 1$ take both signs. For item 2, $g_i = 1$ forces $m_i \ne 0$ and $s_i f_i = m_i$, hence $s_i \ne 0$, and the equation of patch $i$ reads $s_i \big(\sum_j d_{ij} f_j u_j^* - f_i u_i^*\big) = 0$. The Mouquet–Loreau metapopulation model, $\dot u_i = (1 - u_i) \sum_j d_{ij} b_j u_j - m_i u_i$, is the case $s_i(x) = 1 - x$, $f_i(x) = b_i$, $m_i(x) = m_i$, with $g_i(x) = b_i(1 - x)/m_i$.

## Sources

- R. S. Cantrell, C. Cosner, Y. Lou, S. J. Schreiber, "Evolution of natal dispersal in spatially heterogenous environments", arXiv:1608.08314v2 (2016): Section 2 (the model (2.1), assumptions (A1)–(A4), the patch fitness (2.2), the Mouquet–Loreau model in Section 2.1.1, Theorem 1 in Section 2.2) and Section 3.1 (Lemma 3.1, characterizing $u^*$ as an equilibrium by the ideal free condition). <https://doi.org/10.48550/arXiv.1608.08314> Published version: Mathematical biosciences 283 (2017): 136-144, <https://doi.org/10.1016/j.mbs.2016.11.003>.
