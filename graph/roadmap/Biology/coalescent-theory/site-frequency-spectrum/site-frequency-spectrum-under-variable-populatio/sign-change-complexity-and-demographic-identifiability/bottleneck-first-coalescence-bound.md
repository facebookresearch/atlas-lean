# First-coalescence bound for ordered bottleneck histories

Fix a piecewise-constant bottleneck family $\mathcal F_{I,J}$ with integer epoch counts $I,J\ge1$, bottleneck duration $\tau_B>0$, bottleneck size $\varepsilon>0$, and jump increment $\delta>0$. Let $\eta,\zeta\in\mathcal F_{I,J}$ satisfy $\eta(t)\le\zeta(t)$ for all $t\ge0$. For an integer $m\ge2$, write $a_m=\binom{m}{2}$ and let $c_m(\rho)$ be the mean waiting time to the first merger of $m$ lineages sampled at time zero under history $\rho$, with pairwise merger rate $1/\rho(t)$ at time $t$ before sampling. Then

$$
0\le c_m(\zeta)-c_m(\eta)\le \frac{J\delta}{a_m}\exp\!\left(-\frac{a_m\tau_B}{\varepsilon}\right).
$$

## Depends on

- [Bottleneck family: common grid and sizes](../bottleneck-family.md)
- [Equal spacing of the finite older epochs](../equally-spaced.md)
- [History indexed by binary choices](../history-2.md)
- [Expected epoch lengths and first-coalescence means](epoch-lengths-first-coalescence-means.md)

## Proof depends on

- [Lineage counts and epoch lengths for piecewise-constant histories](../piecewise-constant-demography.md)

## Grid convention

Let $I,J\ge 1$ be integers. Fix a grid $0=t_0<t_1<\cdots<t_{I+J-1}<t_{I+J}=\infty$ and a real number $\tau_A>0$ such that $t_{I+j}-t_{I+j-1}=\tau_A$ for $1\le j<J$. Fix sizes $N_1,\ldots,N_I>0$ with $N_I=\min_{1\le i\le I}N_i$, and put $\varepsilon=N_I$ and $\tau_B=t_I-t_{I-1}$. Fix $h>\varepsilon$ and $\delta>0$. The bottleneck family $\mathcal F_{I,J}$ consists of the histories indexed by $w=(w_0,\ldots,w_{J-1})\in\{0,1\}^J$. A history has size $N_i$ on $[t_{i-1},t_i)$ for $1\le i\le I$ and size $h+\delta\sum_{\ell=0}^{j}w_\ell$ on $[t_{I+j},t_{I+j+1})$ for $0\le j<J$. The grid intervals are epochs even when two successive sizes agree.

## Related topics

- [Absolute difference of the first-coalescence means](../abs-first-coal-mean-sub-le.md): the same bound for any two members of the family, without an order between them.

## Sources

- J. Terhorst and Y. S. Song, Fundamental limits on the accuracy of demographic inference based on the sample frequency spectrum, Proc. Natl. Acad. Sci. USA 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112, arXiv:1505.04228v1, §3.2, family construction on preprint p. 5, Figure 1, equation (9) and Lemma 2, equation (11); §5, proof of Lemma 2, preprint pp. 11–12.
