# Two spring-coupled carts driven at angular frequency three

Two undamped carts have masses $2$ and $1$. A spring of stiffness $4$ connects the first to a wall, and one of stiffness $2$ connects the carts. Apply the force $2\cos(3t)$ to the second cart only. For the displacement column $x$ in cart order the equation is

$$x''=\begin{pmatrix}-3&1\\2&-2\end{pmatrix}x+\binom{0}{2}\cos(3t).$$

The general solution is

$$
x(t)=\binom{1}{2}(a_1\cos t+b_1\sin t)
+\binom{1}{-1}(a_2\cos(2t)+b_2\sin(2t))
+\binom{1/20}{-3/10}\cos(3t),
$$

with four arbitrary real constants $a_1,b_1,a_2,b_2$.

## Depends on

- [Harmonic forcing of a constant second-order system](harmonic-forcing-of-a-constant-second-order-system.md)

## Proof depends on

- [Free modes of two carts with one wall spring](free-modes-of-two-carts-with-one-wall-spring.md): the two free angular frequencies are $1$ and $2$.
- [Nonresonant cosine response of a second-order system](nonresonant-cosine-response.md): at frequency $3$ the shifted matrix gives the particular displacement.

## Expansion

Attach the superposition step that adds one particular motion to all unforced motions in Lebl, §3.6.3, p. 159 and Example 3.6.3, p. 160.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.6.3, Example 3.6.3, pp. 159–160; the underlying free system is §3.6.2, Example 3.6.1, pp. 154–155.
