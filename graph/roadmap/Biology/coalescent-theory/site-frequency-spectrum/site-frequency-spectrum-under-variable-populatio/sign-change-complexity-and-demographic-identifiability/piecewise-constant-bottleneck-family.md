# Piecewise-constant bottleneck family

Let $I,J\ge 1$ be integers. Fix a grid $0=t_0<t_1<\cdots<t_{I+J-1}<t_{I+J}=\infty$ and a real number $\tau_A>0$ such that $t_{I+j}-t_{I+j-1}=\tau_A$ for $1\le j<J$. Fix sizes $N_1,\ldots,N_I>0$ with $N_I=\min_{1\le i\le I}N_i$, and put $\varepsilon=N_I$ and $\tau_B=t_I-t_{I-1}$. Fix $h>\varepsilon$ and $\delta>0$. The bottleneck family $\mathcal F_{I,J}$ consists of the histories indexed by $w=(w_0,\ldots,w_{J-1})\in\{0,1\}^J$. A history has size $N_i$ on $[t_{i-1},t_i)$ for $1\le i\le I$ and size $h+\delta\sum_{\ell=0}^{j}w_\ell$ on $[t_{I+j},t_{I+j+1})$ for $0\le j<J$. The grid intervals are epochs even when two successive sizes agree.

## Depends on

- [Lineage counts and epoch lengths for piecewise-constant histories](../piecewise-constant-demography.md)

## Proof depends on

None.

## Sources

- J. Terhorst and Y. S. Song, Fundamental limits on the accuracy of demographic inference based on the sample frequency spectrum, Proc. Natl. Acad. Sci. USA 112 (2015), 7677–7682, doi:10.1073/pnas.1503717112, arXiv:1505.04228v1, §3.2, family construction on preprint p. 5 and Figure 1.
