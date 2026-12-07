# Global survival criterion for ageing F-BRWs

This page is about global survival in a branching random walk with ageing whose generation-by-generation counterpart has finitely many types of neighbourhoods. It asks for which values of the reproduction parameter the population survives globally.

**Model.** On a countable set $X$ each individual lives an Exp(1) lifetime; an individual born at $x$ at time $\bar t$ places children at $y$ at the arrival times of a Poisson process of intensity $\lambda r_{xy}(t - \bar t)$, with $\lambda>0$ and $r_{xy} \in L^1_{\mathrm{loc}}([0,\infty))$ non-negative (reproduction varies with age, e.g. rising to a peak and then declining). The mean offspring matrix is $m_{xy} = \lambda k_{xy}$ with

$$k_{xy} = \int_0^\infty r_{xy}(s)\,e^{-s}\,ds, \qquad \sup_{x\in X}\sum_{y\in X} m_{xy} < \infty .$$

Let $K=(k_{xy})_{x,y\in X}$ and let $k^{(n)}_{xy}$ be the entries of $K^n$. Here $\sum_y$ is the sum over all $y\in X$, so $\sum_y k^{(n)}_{xy}$ is the row sum of $K^n$ at $x$, and $\liminf_n$ is the limit inferior as $n\to\infty$. *Global survival* from $x$ means that the population started from one individual at $x$ never dies out with positive probability.

The *discrete-time counterpart* of the process is the generation-by-generation BRW with mean matrix $\lambda K$, in which each individual is replaced by the children it places during its lifetime. It is an $\mathcal{F}$-BRW in the sense of Bertacchi and Zucca if there are a finite set $Y$ and a surjection $g:X\to Y$ such that the joint law of the numbers of children an individual at $x$ places in the classes $g^{-1}(j)=\{z\in X: g(z)=j\}$, $j\in Y$, depends only on $g(x)$ (for an ageing BRW this holds, for example, when each $\sum_{z\in g^{-1}(j)}r_{xz}(\cdot)$ depends only on $(g(x),j)$; transitive and quasi-transitive BRWs are examples).

**Theorem.** If the discrete-time counterpart of the process is an $\mathcal{F}$-BRW, then global survival from $x$ holds iff $\lambda > 1/\liminf_n\bigl(\sum_y k^{(n)}_{xy}\bigr)^{1/n}$.

## Expansion

Ageing changes the timing of births but, because lifetimes are Exp(1), each individual's expected lifetime offspring at $y$ is exactly $\lambda k_{xy}$, where $e^{-s}$ is the probability of being alive at age $s$. Survival questions depend only on the embedded generation-by-generation process, a discrete-time BRW with this mean matrix, so the classical spectral-radius criteria transfer with $K$ in place of the constant-rate matrix. Lowering late-life fertility therefore raises the survival thresholds by reducing $k_{xy}$, even when peak fertility is unchanged.

## Sources

- D. Bertacchi, E. Montanaro, F. Zucca, "Branching random walks with ageing", *Mathematics* 14(6) (2026), 1088, Theorem 3.3, <https://doi.org/10.3390/math14061088> (preprint arXiv:2602.22783).
