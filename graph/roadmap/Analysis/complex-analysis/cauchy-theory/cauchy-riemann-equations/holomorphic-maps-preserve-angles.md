# A holomorphic function with nonzero derivative preserves angles

A *smooth path* is a continuous map $\gamma : [a, b] \to \mathbb{C}$, for real numbers $a < b$, whose derivative $\gamma'$ exists on $(a, b)$ and has one-sided limits at $a$ and $b$, taken as $\gamma'(a)$ and $\gamma'(b)$, such that $\gamma'$ is continuous and nonzero on $[a, b]$. Its tangent vector at a parameter $t$ is $\gamma'(t)$, viewed as a vector of $\mathbb{R}^2 = \mathbb{C}$.

Let $G \subseteq \mathbb{C}$ and let $f : G \to \mathbb{C}$ be [holomorphic](holomorphic-function.md) at $p \in G$ with $f'(p) \neq 0$. Let $\gamma_1$ and $\gamma_2$ be smooth paths through $p$, say $\gamma_1(t_1) = \gamma_2(t_2) = p$, and let $\varphi$ be the angle between their tangent vectors $\gamma_1'(t_1)$ and $\gamma_2'(t_2)$. Then the image paths $f \circ \gamma_1$ and $f \circ \gamma_2$, defined for parameters near $t_1$ and $t_2$, meet at $f(p)$; their tangent vectors there are $f'(p)\,\gamma_1'(t_1)$ and $f'(p)\,\gamma_2'(t_2)$, both nonzero, and the angle between them is again $\varphi$.

## Depends on

- [Holomorphic function](holomorphic-function.md)
- [Complex derivative at a point](complex-derivative.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative of $f \circ \gamma$ at $t$ is $f'(\gamma(t))\,\gamma'(t)$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6 (August 2025), open textbook, <https://matthbeck.github.io/papers/complex.pdf>: Proposition 2.2.6, §2.2, p. 28, where the angle between two paths at a common point is read, in the proof, as the angle between their tangent vectors there; smooth paths are Definition 1.4.11, §1.4, pp. 13–14, with its footnote on the endpoints.
