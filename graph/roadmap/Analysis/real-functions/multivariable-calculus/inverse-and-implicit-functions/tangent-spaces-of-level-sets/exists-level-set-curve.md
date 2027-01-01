# Kernel vectors are velocities of local curves in a level set

Let $E$ be a real normed
space, not necessarily complete, and let $f : E \to \mathbb{R}$ have a strict derivative $f'$ at
$x \in E$ that is surjective. Then for every $v \in E$ with $f'(v) = 0$ there is a curve
$\varphi : \mathbb{R} \to E$ with $\varphi(0) = x$ and $\varphi'(0) = v$ such that
$f(\varphi(t)) = f(x)$ for all $t$ in some neighbourhood of $0$. The Banach-space case is a
special case.

Proof: Choose $u$ with $f'(u) = 1$ and restrict $f(x + \cdot)$ to the plane spanned by $u$ and
$v$. This plane is finite-dimensional, hence complete, so the implicit function theorem gives a
local curve there tangent to $v$; translate it back by $x$.
