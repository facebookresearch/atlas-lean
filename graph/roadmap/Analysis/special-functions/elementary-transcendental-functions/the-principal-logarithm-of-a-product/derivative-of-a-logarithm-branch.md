# Derivative of a logarithm branch

Let $L$ be a branch of the logarithm on a region $U\subseteq\mathbb C$. At every $z\in U$, the complex derivative of $L$ exists and equals $1/z$.

## Depends on

- [Branch of the complex logarithm](branch-of-the-complex-logarithm.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../real-and-complex-exponential-functions/complex-exponential-derivative.md)

## Expansion

- Prove that if $G,H\subseteq\mathbb C$ are open, $f\colon G\to H$ is a bijection with inverse $g$, $w_0\in H$, $f$ is differentiable at $g(w_0)$ with $f'(g(w_0))\ne0$ and $g$ is continuous at $w_0$, then $g$ is differentiable at $w_0$ with $g'(w_0)=1/f'(g(w_0))$ (Beck et al., 2025, Proposition 2.2.8).
- Prove that $\exp w\ne0$ for every $w\in\mathbb C$ (stated without proof in Beck et al., 2025, Proposition 3.4.2).
- Prove that the image $L(U)$ is open (used without proof in Beck et al., 2025, proof of Proposition 3.5.4).
- Prove that $\exp$ restricted to $L(U)$ is a bijection onto $U$ with inverse $L$ (stated without proof in Beck et al., 2025, §3.6, Exercise 3.6.47).

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, [*A First Course in Complex Analysis*](https://matthbeck.github.io/papers/complex.pdf), edition 1.6 (August 2025), §3.5, Proposition 3.5.4, p. 52, for the derivative $1/z$ of a logarithm branch. Its proof applies Proposition 2.2.8 (§2.2, pp. 28–29); the restricted inverse identities are posed as an exercise in §3.6, Exercise 3.6.47 (p. 58). Neither passage proves that the branch image is open, an input to this application of the inverse differentiation rule.

## Related topics

- [The principal logarithm is holomorphic on the slit plane with derivative $1/z$](../principal-logarithm-holomorphic.md)
