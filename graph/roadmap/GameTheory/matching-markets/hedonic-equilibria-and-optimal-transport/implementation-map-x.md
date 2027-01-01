# The implementation map $\Phi$

Let $X$ and $Y$ be topological spaces and let $\varphi$ be a [generating function](generating-function.md) on $X \times Y \times \mathbb R$. For any function $v:Y\to\mathbb R$, define $\Phi v$ on $X$ by

$$\Phi v(x)=\sup_{y\in Y}\varphi(x,y,v(y)).$$

The supremum is taken in the extended real line. It is $-\infty$ if $Y$ is empty and $+\infty$ if the values are unbounded above. No boundedness or continuity of $v$ is required.

## Sources

Source: Georg Nöldeke and Larry Samuelson, *The implementation duality*, Econometrica 86 (2018), 1283–1324, Section 3.1, equation (8) (not read; unverified). <https://doi.org/10.3982/ECTA13307>
