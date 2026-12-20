# The implementation map $\Psi$

Let $X$ and $Y$ be topological spaces and let $\varphi$ be a [generating function](generating-function.md) on $X \times Y \times \mathbb R$. Write $\psi$ for its [inverse](inverse-generating-function.md), so that $\psi(y,x,u)$ solves $\varphi(x,y,v)=u$ for $v$. For any function $u:X\to\mathbb R$, define $\Psi u$ on $Y$ by

$$\Psi u(y)=\sup_{x\in X}\psi(y,x,u(x)).$$

The supremum is taken in the extended real line. It is $-\infty$ if $X$ is empty and $+\infty$ if the values are unbounded above. No boundedness or continuity of $u$ is required.

## Sources

Source: Georg Nöldeke and Larry Samuelson, *The implementation duality*, Econometrica 86 (2018), 1283–1324, Section 3.1, equation (9) (not read; unverified). <https://doi.org/10.3982/ECTA13307>
