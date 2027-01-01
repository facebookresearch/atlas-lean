# Implementation by a profile on $X$

Let $X$ and $Y$ be topological spaces and let $\varphi$ be a [generating function](generating-function.md) on $X \times Y \times \mathbb R$. Write $\psi$ for its [inverse](inverse-generating-function.md), so that $\psi(y,x,u)$ solves $\varphi(x,y,v)=u$ for $v$. Let $u:X\to\mathbb R$ and $v:Y\to\mathbb R$ be arbitrary functions and $b:Y\to X$ an assignment. Then $u$ **implements** $(v,b)$ if for every $y\in Y$ both conditions hold:

$$\psi(y,x,u(x))\le v(y)\quad\text{for every }x\in X,\qquad \psi(y,b(y),u(b(y)))=v(y).$$

Thus the assigned choice must attain the maximum. If $Y$ is empty the condition is vacuous; if only $X$ is empty there is no such assignment.

## Sources

Source: Georg Nöldeke and Larry Samuelson, *The implementation duality*, Econometrica 86 (2018), 1283–1324, Section 2.3, equations (5)–(6) (not read; unverified). <https://doi.org/10.3982/ECTA13307>
