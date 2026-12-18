# One-sided Laplace transform of a delayed signal

Let $a\ge 0$ and $s\in\mathbb R$. Suppose $f:[0,\infty)\to\mathbb R$ has one-sided Laplace transform with value $F$ at $s$. Define $g:[0,\infty)\to\mathbb R$ by

$$
g(t)=\begin{cases}
0,&0\le t<a,\\
f(t-a),&t\ge a.
\end{cases}
$$

Then $g$ has one-sided Laplace transform with value $e^{-as}F$ at the same $s$.

## Depends on

- [Laplace transform with a given value](has-laplace.md)

## Proof depends on

None.

## Sources

- Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, 6th ed., version 6.12 (2026), [§6.2.3, equation (6.1), p. 302](https://www.jirka.org/diffyqs/diffyqs.pdf#page=302) and [§6.2.6, tail-integral substitution, p. 305](https://www.jirka.org/diffyqs/diffyqs.pdf#page=305).
