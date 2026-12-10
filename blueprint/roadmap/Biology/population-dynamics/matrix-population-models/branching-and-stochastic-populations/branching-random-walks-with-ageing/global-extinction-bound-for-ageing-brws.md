# Global extinction bound for ageing BRWs

This page is about global extinction in a branching random walk with ageing, in which reproduction rates depend on the age of the parent while lifetimes stay exponential. It concerns the global critical parameter and how it compares with the growth of the rows of the mean offspring matrix.

**Model.** On a countable set $X$ each individual lives an Exp(1) lifetime; an individual born at $x$ at time $\bar t$ places children at $y$ at the arrival times of a Poisson process of intensity $\lambda r_{xy}(t - \bar t)$, with $\lambda>0$ and $r_{xy} \in L^1_{\mathrm{loc}}([0,\infty))$ non-negative (reproduction varies with age, e.g. rising to a peak and then declining). The mean offspring matrix is $m_{xy} = \lambda k_{xy}$ with

$$k_{xy} = \int_0^\infty r_{xy}(s)\,e^{-s}\,ds, \qquad \sup_{x\in X}\sum_{y\in X} m_{xy} < \infty .$$

Let $K=(k_{xy})_{x,y\in X}$ and let $k^{(n)}_{xy}$ be the entries of $K^n$. Here $\sum_y$ is the sum over all $y\in X$, so $\sum_y k^{(n)}_{xy}$ is the row sum of $K^n$ at $x$, and $\liminf_n$ is the limit inferior as $n\to\infty$. *Global survival* from $x$ means that the population started from one individual at $x$ never dies out with positive probability. $\lambda_w(x)$ is the corresponding critical parameter: the infimum of the $\lambda>0$ for which there is global survival from $x$. "a.s." means almost surely.

**Theorem.** $\lambda_w(x) \ge 1/\liminf_n\bigl(\sum_y k^{(n)}_{xy}\bigr)^{1/n}$, so the process dies out a.s. below this value.

## Expansion

Ageing changes the timing of births but, because lifetimes are Exp(1), each individual's expected lifetime offspring at $y$ is exactly $\lambda k_{xy}$, where $e^{-s}$ is the probability of being alive at age $s$. Survival questions depend only on the embedded generation-by-generation process, a discrete-time BRW with this mean matrix, so the classical spectral-radius criteria transfer with $K$ in place of the constant-rate matrix. Lowering late-life fertility therefore raises the survival thresholds by reducing $k_{xy}$, even when peak fertility is unchanged.

## Sources

- D. Bertacchi, E. Montanaro, F. Zucca, "Branching random walks with ageing", *Mathematics* 14(6) (2026), 1088, Theorem 3.2, <https://doi.org/10.3390/math14061088> (preprint arXiv:2602.22783).
