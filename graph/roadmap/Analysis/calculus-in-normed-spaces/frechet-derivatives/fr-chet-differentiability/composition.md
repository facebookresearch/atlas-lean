# Fréchet derivative of a composition

Let $K$ be a nontrivially normed field. Let $E,F$ be normed $K$-vector spaces and let $G$ be a topological $K$-vector space with continuous addition and scalar multiplication. Suppose $f:E\to F$ has Fréchet derivative $A$ at $x\in E$, and $g:F\to G$ has Fréchet derivative $B$ at $f(x)$. Then $g\circ f$ has Fréchet derivative $B\circ A$ at $x$.

## Remarks

These remarks are derived here, not taken from the sources below. For a neighbourhood $U$ of $0$ in $G$ and $w\in G$ put $\operatorname{gauge}_U(w)=\inf\{|c|:c\in K,\ w\in cU\}$, with $\inf\emptyset=\infty$. That $g$ has Fréchet derivative $B$ at $y\in F$ means that $B$ is linear and continuous and that, for every $U$, the remainder $\rho(k)=g(y+k)-g(y)-Bk$ satisfies $\operatorname{gauge}_U(\rho(k))=o(\|k\|)$ as $k\to0$.

With this definition the chain rule holds more generally when addition on $G$ is continuous and $0$ has a basis of balanced neighbourhoods, that is, of sets $V$ with $cV\subseteq V$ for $|c|\le1$. This includes discrete $G$, on which scalar multiplication is not continuous unless $G=0$. Indeed, given $U$ choose a balanced neighbourhood $V$ of $0$ with $V+V\subseteq U$. Then $\operatorname{gauge}_U(v+w)\le\max(\operatorname{gauge}_V(v),\operatorname{gauge}_V(w))$: of two scaling factors use the one of larger absolute value for both summands. Apply this to the remainder of $g$ at the increment $f(x+h)-f(x)$ and to the image under $B$ of the remainder of $f$. The first is $o(\|h\|)$ since the increment is $O(\|h\|)$, the second since $B$ is linear and continuous.

Continuous addition alone does not suffice. On the real vector space $G=\mathbb R^2$ give the first coordinate its usual topology and the second the additive group topology in which the sets $m\mathbb Z$, $m\ge1$, form a basis of neighbourhoods of $0$. At $0$ take $f(t)=t+t^2$ and $g(y)=(y,y^4)$. Their derivatives are the identity and $u\mapsto(u,0)$: every vector $(0,s)$ has gauge zero for every $U$, since $U$ contains some $\{0\}\times m\mathbb Z$ and $s$ can be divided by arbitrarily large multiples of $m$. But the remainder $(t^2,(t+t^2)^4)$ of $g\circ f$ has infinite gauge for $U=(-1,1)\times\mathbb Z$ at all small $t\ne0$, since a scaling factor $c$ would need both $|c|>t^2$ and $|c|\le|t+t^2|^4$.

## Sources

- [Mathlib, `HasFDerivAt.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Comp.lean#L103-L105), for the stated formulation.
- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Theorem 8.3.7, p. 38, for the chain rule for maps between open Euclidean sets.
