# Fibonacci form of second-cousin ancestor counts

Under Lachance's model, where every mating is between second cousins, this page asks for a closed form for the number of distinct ancestors of an individual t generations back, in terms of the Fibonacci numbers.

**Model.** In a large biparental population with equal sex ratio, every mating is between $n$th cousins ($n\ge0$; $n=0$ is sibling mating), so each mating pair shares one ancestral pair $g=n+1$ generations earlier. Let $A_t$ be the number of distinct genealogical ancestors of an individual $t$ generations back (Lachance's model). Then

$$A_t=\begin{cases}2^t,&0\le t\le g,\\ 2A_{t-1}-A_{t-g},&t\ge g+1,\end{cases}$$

since each new generation doubles the ancestors except that the pairs shared by cousin matings $g$ generations earlier are counted only once. The Fibonacci sequence $f$ has $f_0=0$, $f_1=1$ and $f_t=f_{t-1}+f_{t-2}$ for $t\ge2$.

**Theorem.** For second-cousin mating ($g=3$), $A_t=2f_{t+2}-2$ for $t\ge1$, where $f$ is the Fibonacci sequence ($f_0=0$, $f_1=1$).

## Sources

- E. Heinrich Mora and N. A. Rosenberg, "An $n$th-cousin mating model and the $n$-anacci numbers", The Fibonacci Quarterly 64 (2026), 270–280, <https://doi.org/10.1080/00150517.2025.2581296>. Numbering as in the preprint arXiv:2506.16577v1, <https://arxiv.org/abs/2506.16577v1>: Corollary 2 (Section 3).
