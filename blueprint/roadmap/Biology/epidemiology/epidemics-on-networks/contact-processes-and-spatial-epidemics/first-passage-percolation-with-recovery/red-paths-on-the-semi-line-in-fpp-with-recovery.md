# Red paths on the semi-line in FPP with recovery

This page concerns first passage percolation (FPP) with recovery on the semi-line. The model describes an epidemic in which infected vertices recover while the infection keeps spreading. The question is how long the longest path of currently infected vertices gets as time grows, and whether infected vertices persist at all.

**Model.** Take $G=\mathbb{N}$, the semi-line. Its vertices are the integers from its endpoint $o$ onward, and its edges join consecutive integers. Put i.i.d. Exponential$(1)$ passage times $T_e$ on the edges and i.i.d. Exponential$(\gamma)$ recovery clocks $C_v$, $\gamma>0$, on the vertices. Vertex $v$ is *reached* at its first-passage time

$$\tau_v = \inf_{\pi: o \to v} \sum_{e \in \pi} T_e,$$

where the infimum runs over paths $\pi$ from $o$ to $v$. Vertex $v$ is *red* (infected) during $[\tau_v, \tau_v + C_v)$ and *black* (recovered) afterwards, and it never turns red again. Recovery changes colours but does not slow the spread. Let $H_t$ be the number of vertices of the longest (oriented) red path at time $t$.

**Theorem.** If $G = \mathbb{N}$, then for every $\gamma > 0$, almost surely

$$\limsup_{t\to\infty} \frac{H_t \log\log t}{\log t} = 1, \qquad \liminf_{t\to\infty} H_t = 0 .$$

## Expansion

On $\mathbb{N}$, vertex $n$ is reached at time $\tau_n = \sum_{i<n} T_{(i,i+1)} \approx n$, and a red path ending near the front is a run of consecutive vertices whose recovery clocks outlast the remaining passage times; such runs have factorial-type tails, $\mathbb{P}(\text{run} \ge m) = \prod_{k=1}^{m-1}(1 + k\gamma)^{-1} = e^{-(1+o(1))\,m\log m}$ (Lemma 3.5 and (3.4)), so the record run length among the $n \approx t$ reached vertices is of order $\log n/\log\log n$, while infinitely often the most recently reached vertex recovers before the next is reached, leaving no red vertex.

## Sources

- Elisabetta Candellero and Tom Garcia-Sanchez, "First passage percolation with recovery", Stochastic Processes and their Applications 179 (2025), 104512, <https://doi.org/10.1016/j.spa.2024.104512>; numbering as in arXiv:2402.03930: Theorem 1.1.
