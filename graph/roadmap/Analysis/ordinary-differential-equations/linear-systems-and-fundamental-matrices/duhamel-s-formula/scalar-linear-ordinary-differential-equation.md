# Scalar linear ordinary differential equation

Let $I\subseteq\mathbb R$ be an open interval, $n\ge1$, and $a_0,\ldots,a_n,g:I\to\mathbb R$ with $a_n$ not identically zero. A differential equation of order $n$ for a real unknown $y:I\to\mathbb R$ is **linear** if it can be written as

$$
\sum_{j=0}^{n} a_j(t)\,y^{(j)}(t)=g(t).
$$

Here $y^{(0)}=y$, higher superscripts denote successive derivatives with respect to $t$, and the coefficients $a_j$ and the right-hand side $g$ depend only on $t$. The order is the highest derivative order that occurs. A solution is an $n$-times differentiable function $y:I\to\mathbb R$ satisfying the equation at each $t\in I$. The associated **homogeneous** equation has the same coefficients and right-hand side zero.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the derivative here is in one real variable.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §0.2.2, p. 10 (solution); §0.3, pp. 17–19 (one independent variable, order, equation (2), and its homogeneous form).
