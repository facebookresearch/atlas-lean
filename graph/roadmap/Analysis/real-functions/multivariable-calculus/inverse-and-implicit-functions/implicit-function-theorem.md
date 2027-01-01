# Implicit function theorem

Let $n,m,k\ge1$ be integers, let $U\subseteq\mathbb R^n\times\mathbb R^m$ be open, and let $F:U\to\mathbb R^m$ be of class $C^k$. Write $D_xF$ and $D_yF$ for the partial derivatives in the two factors. Suppose $(a,b)\in U$, $F(a,b)=0$ and $D_yF(a,b)$ is invertible.

There are open neighbourhoods $A\subseteq\mathbb R^n$ of $a$ and $B\subseteq\mathbb R^m$ of $b$ with $A\times B\subseteq U$ and a unique map $g:A\to B$ such that for all $(x,y)\in A\times B$

$$F(x,y)=0\iff y=g(x).$$

Moreover $g$ is of class $C^k$ and $g(a)=b$. For every $x\in A$, the partial derivative $D_yF(x,g(x))$ is invertible and

$$
Dg(x)=-D_yF(x,g(x))^{-1}D_xF(x,g(x)).
$$

In extensions of $F$ and $g$ to the ambient spaces, the values outside $U$ and $A$, respectively, are unrestricted.

## Related topics

- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., McGraw-Hill, 1976, Chapter 9.
- M. Spivak, *Calculus on Manifolds*, W. A. Benjamin, 1965, Chapter 2.
- Jiří Lebl, *Basic Analysis II*, v6.3, §8.5, Theorem 8.5.6, p. 55. Lebl states the $C^1$ theorem with the derivative formula at the base point; the finite $C^k$ statement and the formula throughout the graph are derived here.
