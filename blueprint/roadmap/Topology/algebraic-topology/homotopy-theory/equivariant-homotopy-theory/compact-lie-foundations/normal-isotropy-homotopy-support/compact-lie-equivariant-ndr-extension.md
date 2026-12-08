# Invariant NDR data give equivariant extension

Let $G$ be compact Lie. Let $A$ be a closed invariant subspace of an unbased CGWH $G$-space $X$. Suppose $u:X\to I$ is invariant, $u^{-1}(0)=A$, and $h:X\times I\to X$ is equivariant with $h_0=\mathrm{id}$, $h|_{A\times I}=\mathrm{id}$ and $h(x,1)\in A$ when $u(x)<1$. Then $A\hookrightarrow X$ has the unbased $G$-HEP.

## Proof sketch

For the interval put $v(y)=y$ and $j(y,s)=(1-s)y$. Specialize May's product-pair homotopy to
\[
k(x,y,t)=
\begin{cases}
(h(x,t),\,j(y,t\,u(x)/y)) & y\ge u(x),\\
(h(x,t\,y/u(x)),\,j(y,t)) & u(x)\ge y.
\end{cases}
\]
At $u(x)=y=0$ use $(x,0)$. The branches agree at equality; May's zero-denominator convention gives continuity. At $t=1$ the second branch has interval coordinate zero. In the first branch either $y=u(x)$, again giving coordinate zero, or $u(x)<y\le1$, so $h(x,1)\in A$. The homotopy fixes $X\times\{0\}\cup A\times I$ throughout. Thus $r=k_1$ is a retraction onto that union. Invariance of $u$ and equivariance of $h$ make $r$ equivariant. Glue the given map and prescribed homotopy on the union and compose with $r$; swap factors to the time-first convention.

## Depends on

- [Equivariant homotopy extension](../level-and-homotopy-support/equivariant-homotopy-extension-property.md)

## Sources

- David M. Roberts and Danny Stevenson, Simplicial principal bundles in parametrized spaces, New York J. Math. 22 (2016), 405–440 — [published source](https://nyjm.albany.edu/j/2016/22-19p.pdf), §3, Lemma 10 and its proof, p. 414, specialized to the one-point base; the NDR conditions are on p. 411.
- J. Peter May, A Concise Course in Algebraic Topology, Chicago1999 — [checked source](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter6 §4 pp45–46, NDR/product-pair criterion and cylinder retraction proof.
