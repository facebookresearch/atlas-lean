# Local survival criterion for ageing BRWs

This page is about local survival in a branching random walk with ageing, in which reproduction rates depend on the age of the parent while lifetimes stay exponential. It asks when the population returns to a fixed site at arbitrarily large times, and how the local critical parameter is computed.

**Model.** On a countable set $X$ each individual lives an Exp(1) lifetime; an individual born at $x$ at time $\bar t$ places children at $y$ at the arrival times of a Poisson process of intensity $\lambda r_{xy}(t - \bar t)$, with $\lambda>0$ and $r_{xy} \in L^1_{\mathrm{loc}}([0,\infty))$ non-negative (reproduction varies with age, e.g. rising to a peak and then declining). The mean offspring matrix is $m_{xy} = \lambda k_{xy}$ with

$$k_{xy} = \int_0^\infty r_{xy}(s)\,e^{-s}\,ds, \qquad \sup_{x\in X}\sum_{y\in X} m_{xy} < \infty .$$

Let $K=(k_{xy})_{x,y\in X}$ and let $k^{(n)}_{xy}$ be the entries of $K^n$. Here $\limsup_{n\to\infty}$, also written $\limsup_n$, is the limit superior as $n\to\infty$. *Local survival* at $x$ means $x$ is visited at arbitrarily large times with positive probability, for the process started from one individual at $x$. $\lambda_s(x)$ is the corresponding critical parameter: the infimum of the $\lambda>0$ for which there is local survival at $x$. The first-return generating function of the mean matrix is

$$\Phi(x,x\mid\lambda)=\sum_{n=1}^\infty \varphi^{(n)}_{xx}\lambda^n,\qquad \varphi^{(n)}_{xx}=\sum_{x_1,\dots,x_{n-1}\in X\setminus\{x\}} k_{xx_1}k_{x_1x_2}\cdots k_{x_{n-1}x},$$

and the supremum below is over real $\lambda$.

**Theorem.** The process survives locally at $x$ iff $\lambda\,\limsup_{n\to\infty}\bigl(k^{(n)}_{xx}\bigr)^{1/n} > 1$, so $\lambda_s(x) = \frac{1}{\limsup_n (k^{(n)}_{xx})^{1/n}} = \sup\{\lambda : \Phi(x,x\mid\lambda) < 1\}$, $\Phi(x,x\mid\lambda)$ being the first-return generating function of the mean matrix.

## Expansion

Ageing changes the timing of births but, because lifetimes are Exp(1), each individual's expected lifetime offspring at $y$ is exactly $\lambda k_{xy}$, where $e^{-s}$ is the probability of being alive at age $s$. Survival questions depend only on the embedded generation-by-generation process, a discrete-time BRW with this mean matrix, so the classical spectral-radius criteria transfer with $K$ in place of the constant-rate matrix. Lowering late-life fertility therefore raises the survival thresholds by reducing $k_{xy}$, even when peak fertility is unchanged.

## Sources

- D. Bertacchi, E. Montanaro, F. Zucca, "Branching random walks with ageing", *Mathematics* 14(6) (2026), 1088, Theorem 3.1, <https://doi.org/10.3390/math14061088> (preprint arXiv:2602.22783).
