# Path components of a homotopy pullback

Let $f\colon X\to B$ and $g\colon Y\to B$ be based maps between path-connected spaces of CW homotopy type, with basepoints $x_0,y_0,b_0$. Let $P$ be the homotopy pullback, modeled by triples $(x,\gamma,y)$ with $\gamma(0)=f(x)$ and $\gamma(1)=g(y)$. The map sending a loop $\ell$ at $b_0$ to the component of $(x_0,\ell,y_0)$ induces a bijection of pointed sets

$$
 f_*\pi_1(X,x_0)\backslash\pi_1(B,b_0)/g_*\pi_1(Y,y_0)\;\cong\;\pi_0(P).
$$

In particular, $P$ is path-connected if and only if each element of $\pi_1(B,b_0)$ is a product of an element of $f_*\pi_1(X,x_0)$ followed by an element of $g_*\pi_1(Y,y_0)$.

## Depends on

- [Homotopy pullback](homotopy-pullback.md)
- [The fundamental groupoid](../../algebraic-topology/homotopy-theory/fundamental-groupoid.md)
- [Path component of a point](../../general-topology/path-component.md)

## Proof sketch

Every triple in $P$ can be joined to a triple over $(x_0,y_0)$ by choosing paths in $X$ and $Y$ to move its endpoints to the basepoints. The remaining path in the triple is then a loop. Moving the endpoints along based loops $a$ in $X$ and $b$ in $Y$ changes the class $h$ of the middle loop to $f_*[a]^{-1}h\, g_*[b]$: the varying path in $B$ gives a homotopy square with sides $f(a)$ and $g(b)$. Conversely that relation can be realized by moving the endpoints along $a$ and $b$ and then taking a homotopy relative to the endpoints. Thus the components are the orbits of the two endpoint actions. The orbit of the identity is precisely the displayed product of images.

## Sources

- J. Peter May and Kate Ponto, *More Concise Algebraic Topology: Localization, Completion, and Model Categories*, University of Chicago Press, 2012, [source edition](https://www.math.uchicago.edu/~may/BOOKS/KateBookFinal.pdf), Definition 2.2.1, pp. 31–32, for the endpoint-path model; Proposition 2.2.2, p. 32, with test space $S^0$, for the two endpoint actions and their orbit set; Corollary 2.2.3, p. 32, for the connectedness criterion.
