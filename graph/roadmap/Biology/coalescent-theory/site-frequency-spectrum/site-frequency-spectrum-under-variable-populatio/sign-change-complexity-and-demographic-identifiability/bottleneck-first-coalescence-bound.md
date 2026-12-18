# First-coalescence bound for ordered bottleneck histories

Fix a piecewise-constant bottleneck family $\mathcal F_{I,J}$ with integer epoch counts $I,J\ge1$, bottleneck duration $\tau_B>0$, bottleneck size $\varepsilon>0$, and jump increment $\delta>0$. Let $\eta,\zeta\in\mathcal F_{I,J}$ satisfy $\eta(t)\le\zeta(t)$ for all $t\ge0$. For an integer $m\ge2$, write $a_m=\binom{m}{2}$ and let $c_m(\rho)$ be the mean waiting time to the first merger of $m$ lineages sampled at time zero under history $\rho$, with pairwise merger rate $1/\rho(t)$ at time $t$ before sampling. Then

$$
0\le c_m(\zeta)-c_m(\eta)\le \frac{J\delta}{a_m}\exp\!\left(-\frac{a_m\tau_B}{\varepsilon}\right).
$$

## Depends on

- [Piecewise-constant bottleneck family](piecewise-constant-bottleneck-family.md)
- [Expected epoch lengths and first-coalescence means](epoch-lengths-first-coalescence-means.md)

## Proof depends on

- [Lineage counts and epoch lengths for piecewise-constant histories](../piecewise-constant-demography.md)

## Sources

- J. Terhorst and Y. S. Song, Fundamental limits on the accuracy of demographic inference based on the sample frequency spectrum, Proc. Natl. Acad. Sci. USA 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112, arXiv:1505.04228v1, §3.2, equation (9) and Lemma 2, equation (11); §5, proof of Lemma 2, preprint pp. 11–12.
