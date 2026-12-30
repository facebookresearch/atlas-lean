# Implementation by a profile on $Y$

Let $X$ and $Y$ be topological spaces and let $\varphi$ be a [generating function](generating-function.md) on $X \times Y \times \mathbb R$. Let $v:Y\to\mathbb R$ and $u:X\to\mathbb R$ be arbitrary functions and $a:X\to Y$ an assignment. Then $v$ **implements** $(u,a)$ if for every $x\in X$ both conditions hold:

$$\varphi(x,y,v(y))\le u(x)\quad\text{for every }y\in Y,\qquad \varphi(x,a(x),v(a(x)))=u(x).$$

Thus the assigned choice must attain the maximum. If $X$ is empty the condition is vacuous; if only $Y$ is empty there is no such assignment.

## Sources

Source: Georg Nöldeke and Larry Samuelson, *The implementation duality*, Econometrica 86 (2018), 1283–1324, Section 2.3, equations (3)–(4) (not read; unverified). <https://doi.org/10.3982/ECTA13307>
