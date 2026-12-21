# Implicit function theorem on open product neighbourhoods

Let $n,m,k\ge1$ be integers,
let $U\subseteq\mathbb R^n\times\mathbb R^m$ be open, and suppose $F:U\to\mathbb R^m$ is
$C^k$. Write $D_xF,D_yF$ for its partial derivatives in the two factors. Suppose $(a,b)\in U$,
$F(a,b)=0$, and $D_yF(a,b)$ is invertible. There are open neighbourhoods $A$ of $a$ and $B$ of
$b$, with $A\times B\subseteq U$, and a $C^k$ function $g:A\to B$ with $g(a)=b$. For each
$(x,y)\in A\times B$, $F(x,y)=0$ if and only if $y=g(x)$, so the function on $A$ is unique.
At every $x\in A$, $D_yF(x,g(x))$ is invertible and
$Dg(x)=-D_yF(x,g(x))^{-1}D_xF(x,g(x))$. Values of $F$ off $U$ and of $g$ off $A$ are not
prescribed.

## Sources

- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf), §8.5, Theorem 8.5.6, p. 55. Lebl states the $C^1$ theorem with the derivative formula at the base point; the finite $C^k$ statement and the formula throughout the graph are derived here.
