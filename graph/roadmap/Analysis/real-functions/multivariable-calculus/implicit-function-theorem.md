# Implicit function theorem

Let $n,m\ge1$ and $k\ge1$ be integers, let $U\subseteq\mathbb R^n\times\mathbb R^m$ be open, and let $F:U\to\mathbb R^m$ be of class $C^k$. Write $D_xF$ and $D_yF$ for the partial derivatives in the two factors. If $(a,b)\in U$, $F(a,b)=0$ and $D_yF(a,b)$ is invertible, then there are open sets $A\subseteq\mathbb R^n$ with $a\in A$ and $B\subseteq\mathbb R^m$ with $b\in B$, with $A\times B\subseteq U$, and a map $g:A\to B$ such that for all $(x,y)\in A\times B$

$$F(x,y)=0\iff y=g(x),$$

so that $g$ is the only map from $A$ to $B$ with this property. Moreover $g$ is of class $C^k$, $g(a)=b$, and for every $x\in A$ the partial derivative $D_yF(x,g(x))$ is invertible and $Dg(x)=-D_yF(x,g(x))^{-1}D_xF(x,g(x))$. The statement prescribes no values of $F$ outside $U$ or of $g$ outside $A$.

## Related topics

- [Inverse function theorem](../../calculus-in-normed-spaces/inverse-function-theorem.md): a $C^k$ map between open subsets of $\mathbb R^d$ whose derivative at a point is invertible restricts to a bijection between open neighbourhoods of that point and of its image, with $C^k$ inverse.

## Sources

- W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill, 1976, Chapter 9.
- M. Spivak, *Calculus on Manifolds*, W. A. Benjamin, 1965, Chapter 2.
- Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/realanal2.pdf), §8.5, Theorem 8.5.6, p. 55. Lebl states the $C^1$ theorem with the derivative formula at the base point; the finite $C^k$ statement and the formula throughout the graph are derived here.
